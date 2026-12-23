/-
Bit-exact OCaml / Zarith / glibc float behaviour in pure Lean (new support code, no single
OCaml file). Specification sources:
* Zarith 1.14 `z.ml:416-440` (`round_to_float`, `Z.to_float`), `q.ml:87-94` (`Q.of_float`), `q.ml:204-290`
  (`Q.to_float`), `caml_z.c` `ml_z_of_float` (`Z.of_float`);
* OCaml 5.5 `stdlib.ml:277-287` (`valid_float_lexem`, `string_of_float`), `runtime/floats.c:175`
  (`caml_format_float` = C `snprintf`, `HAS_BROKEN_PRINTF` is not set on Linux);
* glibc `printf` `%.<p>g` (ISO C 7.21.6.1: exact decimal value of the binary double, rounded to nearest with ties to
  even, `%e` style iff `X < -4 ∨ X ≥ P`, trailing zeros and a bare `.` removed, exponent with sign and ≥ 2 digits).

Design
* Every computation is done on the 64-bit IEEE pattern as a `Nat` (`*_bits` functions) with exact `Nat`/`Int`
  arithmetic; only the final wrappers convert with `Float.ofBits` / `Float.toBits`. No Lean `Float` arithmetic,
  `Float.ofNat`, `Float.ofInt`, `Float.ofScientific` or `Float.toString` is used, so the results are fully determined by
  the definitions below (and provable about).
* The C primitives the Zarith code calls (`Int64.to_float`, `float_of_int`, `ldexp`, `-.`, `/.`) are modelled exactly:
  "compute the exact real result, then round to nearest even" (`round_bits`), which is what IEEE 754 prescribes in the
  default rounding mode that OCaml never changes.
* `Z.to_float` and `Q.to_float` are LITERAL ports of the Zarith algorithms (round-to-odd on 55 bits, the subnormal
  offset trick, the `n <= -1080` shortcut) on top of these primitives, not a direct call of `round_bits`; that they are
  correctly rounded is a property of Zarith (candidate theorem; checked by the test on all golden inputs, which also
  compares them against the direct `round_bits` specification).

OCaml/Zarith quirk reproduced: `Q.to_float` of a NEGATIVE value that underflows to
zero on q.ml's subnormal path (`-1080 < n <= -1023`, e.g. `-1/2^1076`) returns `+0.0`, not the correctly rounded
`-0.0`: there `f = Z.to_float (offset + quo)` equals `Z.to_float offset` and `f -. offset` is `+0.0` in round-to-nearest.
(`Num.to_string` then prints `0`, not `-0`.) Values below that range take the `n <= -1080` shortcut and do get `-0.0`.

Deviations
* NaN sign/payload: Lean 4.36's `Float.toBits` canonicalises every NaN to `0x7FF8000000000000`
  (`-(0.0/0.0)` and `Float.ofBits 0xFFF8000000000000` both read back as `7ff8…`). glibc prints a NaN
  with the sign bit set as `-nan` (x86's default NaN, e.g. OCaml `0. /. 0.` or `infinity -. infinity`, is negative), but
  at the `Float` level the port can only ever see positive NaN and prints `nan`. The bits-level functions
  (`format_g_bits`) do print `-nan` for a negative NaN pattern. Not reproducible without changing Lean's `Float`.
* `Z.to_float`'s fast path tests `Obj.is_int` (the value fits OCaml's 63-bit `int`); modelled as the range test
  `[-2^62, 2^62-1]`. Both the fast path (`float_of_int`) and the `numbits <= 63` path (`Int64.to_float`) are a single
  correctly rounded conversion, so the distinction is not observable.

Findings about Lean's own conversions: on every
input tried, `Float.ofNat` / `Float.ofInt` / `Float.ofScientific` WERE correctly rounded (including sticky bits far
below the top 64 bits, e.g. `2^100+2^47+1`, and `2^1024` → inf), contrary to the note in `Util/Zarith.lean`; they are
not used here anyway. `Float.toString` is `%f`-like with 6 decimals (`0.100000`), unrelated to `%g`.
-/
import SpecTec.Xl.Num

namespace SpecTec.Util.OCamlFloat

open SpecTec.Xl.Num (Q)

/-! ## IEEE 754 binary64 patterns (no OCaml counterpart) -/

/-- The sign bit `2^63`. -/
def sign_bit : Nat := 9223372036854775808
/-- `2^52` (the implicit bit). -/
def two52 : Nat := 4503599627370496
/-- Bit pattern of `+infinity`. -/
def inf_bits : Nat := 0x7FF0000000000000
/-- Bit pattern of OCaml's `nan` (`stdlib.ml:183`: `float_of_bits 0x7F_F8_00_00_00_00_00_01L`). -/
def nan_bits : Nat := 0x7FF8000000000001

/-- Biased exponent field. -/
def exp_field (b : Nat) : Nat := (b / two52) % 2048
/-- Fraction field. -/
def frac_field (b : Nat) : Nat := b % two52
/-- Sign bit set (for patterns `< 2^64`). -/
def neg_bits (b : Nat) : Bool := decide (b ≥ sign_bit)
/-- Not an infinity or a NaN. -/
def is_finite_bits (b : Nat) : Bool := exp_field b != 2047
def is_nan_bits (b : Nat) : Bool := exp_field b == 2047 && frac_field b != 0

/-- Exact decomposition of a finite pattern: value `= (-1)^neg * m * 2^e`. -/
def decode_bits (b : Nat) : Bool × Nat × Int :=
  let neg := neg_bits b
  let ex := exp_field b
  let frac := frac_field b
  if ex == 0 then (neg, frac, -1074) else (neg, frac + two52, (ex : Int) - 1075)

/-- `Nat.log2` of a positive rational `num/den` (floor), from the two `log2`s and one comparison. -/
def ge_pow2 (num den : Nat) (e : Int) : Bool :=
  if e ≥ 0 then decide (num ≥ den * 2 ^ e.toNat) else decide (num * 2 ^ (-e).toNat ≥ den)

/-- Round-to-nearest-even of the positive rational `num/den` (`den > 0`) to a binary64 MAGNITUDE pattern (sign bit
clear); `0` for `num = 0`; `inf_bits` on overflow. With `e = ⌊log2 (num/den)⌋` and quantum `q = max e (-1022) - 52`
the value is `num/den = s * 2^q` with `s < 2^53`; `m` is `s` rounded to an integer (ties to even), and the pattern is
`(q + 1074) * 2^52 + m`: this single formula covers normal numbers, subnormals (`q = -1074`), the carry `m = 2^53` into
the next binade and the carry from the largest subnormal into the smallest normal. -/
def round_bits (num den : Nat) : Nat :=
  if num = 0 then 0
  else
    let e0 : Int := (Nat.log2 num : Int) - (Nat.log2 den : Int)
    let e : Int := if ge_pow2 num den e0 then e0 else e0 - 1
    let q : Int := max e (-1022) - 52
    let (a, c) : Nat × Nat := if q ≥ 0 then (num, den * 2 ^ q.toNat) else (num * 2 ^ (-q).toNat, den)
    let m := a / c
    let r := a % c
    let m' := if 2 * r > c || (2 * r == c && m % 2 == 1) then m + 1 else m
    let bits := (q + 1074).toNat * two52 + m'
    if bits ≥ inf_bits then inf_bits else bits

/-- Signed rounding (`neg`: result negative; a nonzero value that rounds to zero gives `-0.0`, as in IEEE). -/
def round_signed_bits (neg : Bool) (num den : Nat) : Nat :=
  let r := round_bits num den
  if neg then r + sign_bit else r

/-- Rounding of the dyadic `(-1)^neg * m * 2^e`. -/
def round_dyadic_bits (neg : Bool) (m : Nat) (e : Int) : Nat :=
  if e ≥ 0 then round_signed_bits neg (m * 2 ^ e.toNat) 1 else round_signed_bits neg m (2 ^ (-e).toNat)

/-- Pattern → `Float`. -/
def of_bits (b : Nat) : Float := Float.ofBits (UInt64.ofNat b)
/-- `Float` → pattern (NaNs come back canonical, see the header). -/
def to_bits (f : Float) : Nat := f.toBits.toNat

/-- Exact decomposition of a finite float: `|f| = m * 2^e` (same as `Util.Zarith.float_decode`). -/
def float_decode (f : Float) : Bool × Nat × Int := decode_bits (to_bits f)

/-! ## Exact models of the C primitives used by Zarith (no OCaml counterpart) -/

/-- `Int64.to_float` / `float_of_int` (`cvtsi2sd`, correctly rounded; `0` gives `+0.0`). -/
def int_to_float_bits (x : Int) : Nat := round_signed_bits (decide (x < 0)) x.natAbs 1

/-- C `ldexp` (= `scalbn`): exact unless it overflows / underflows, then rounded; zeros, infinities, NaNs unchanged. -/
def ldexp_bits (b : Nat) (n : Int) : Nat :=
  if !is_finite_bits b then b
  else
    let (neg, m, e) := decode_bits b
    if m == 0 then b else round_dyadic_bits neg m (e + n)

/-- IEEE subtraction `a -. b` for FINITE operands (the only use: `q.ml:283`); exact difference, then rounded; an exact
zero difference is `+0.0` except `(-0.0) -. (+0.0) = -0.0`. Non-finite operands give OCaml's `nan` (unused). -/
def fsub_bits (a b : Nat) : Nat :=
  if !is_finite_bits a || !is_finite_bits b then nan_bits
  else
    let (na, ma, ea) := decode_bits a
    let (nb, mb, eb) := decode_bits b
    let emin := min ea eb
    let va : Int := (if na then -1 else 1) * ((ma * 2 ^ (ea - emin).toNat : Nat) : Int)
    let vb : Int := (if nb then -1 else 1) * ((mb * 2 ^ (eb - emin).toNat : Nat) : Int)
    let d := va - vb
    if d == 0 then (if na && ma == 0 && !nb && mb == 0 then sign_bit else 0)
    else round_dyadic_bits (decide (d < 0)) d.natAbs emin

/-- IEEE division `a /. b` for FINITE operands with `b ≠ 0` (the only use: `q.ml:216`, two exact integers). -/
def fdiv_bits (a b : Nat) : Nat :=
  let (na, ma, ea) := decode_bits a
  let (nb, mb, eb) := decode_bits b
  if !is_finite_bits a || !is_finite_bits b || mb == 0 then nan_bits
  else
    let neg := na != nb
    let e := ea - eb
    if e ≥ 0 then round_signed_bits neg (ma * 2 ^ e.toNat) mb else round_signed_bits neg ma (mb * 2 ^ (-e).toNat)

/-! ## Zarith (local copies: `Util.Zarith` imports this module) -/

/-- `Z.numbits` (number of significant bits of `|x|`). -/
def numbits (x : Int) : Nat := if x = 0 then 0 else x.natAbs.log2 + 1

/-- `Z.logor m 1` / `Int64.logor m 1L` (two's complement: set the lowest bit). -/
def logor_one (m : Int) : Int := if m % 2 == 0 then m + 1 else m

/-- OCaml native `int` range test (`Obj.is_int` on a `Z.t`). -/
def is_small_int (x : Int) : Bool := decide (-4611686018427387904 ≤ x ∧ x ≤ 4611686018427387903)

/-- z.ml:416 `round_to_float x exact` (on `x` already known to fit an `int64`). -/
def round_to_float_bits (m : Int) (exact : Bool) : Nat :=
  -- Unless the fractional part is exactly 0, round m to an odd integer
  let m := if exact then m else logor_one m
  -- Then convert m to float, with the current rounding mode.
  int_to_float_bits m

/-- z.ml:423 `Z.to_float` (literal port; patterns). -/
def z_to_float_bits (x : Int) : Nat :=
  if is_small_int x then
    -- Fast path
    int_to_float_bits x
  else
    let n := numbits x
    if n ≤ 63 then int_to_float_bits x
    else
      let n := n - 55
      -- Extract top 55 bits of x (Z.shift_right: arithmetic shift, rounds towards -oo)
      let top := Int.ediv x ((2 ^ n : Nat) : Int)
      -- Check if the other bits are all zero
      let exact := x == top * ((2 ^ n : Nat) : Int)
      -- Round to float and apply exponent
      ldexp_bits (round_to_float_bits top exact) n

/-- `Z.to_float` (Zarith 1.14; correctly rounded to nearest even, `≥ 2^1024` in magnitude gives an infinity). -/
def z_to_float (x : Int) : Float := of_bits (z_to_float_bits x)

/-- OCaml `float_of_int` (63-bit ints; correctly rounded). -/
def float_of_int (x : Int) : Float := of_bits (int_to_float_bits x)

/-- `ldexp` on floats (C `ldexp`, correctly rounded). -/
def ldexp (f : Float) (n : Int) : Float := of_bits (ldexp_bits (to_bits f) n)

/-- q.ml:204 `Q.to_float`, `NZERO` case (literal port; patterns). `p ≠ 0`, `q > 0`. -/
def q_to_float_nzero_bits (p : Int) (q : Nat) : Nat :=
  let np := numbits p
  let nq := numbits q
  if np ≤ 53 && nq ≤ 53 then
    -- p and q convert to floats exactly; use FP division to get the correctly-rounded result.
    fdiv_bits (int_to_float_bits p) (int_to_float_bits q)
  else
    let negat : Int := if p < 0 then -1 else 1
    -- We define n,p',q' such that p'/q'*2^n=p/q and |p'/q'| is in [1, 2).
    let n : Int := (np : Int) - (nq : Int)
    -- Scaling p/q by 2^n
    let (p', q') : Int × Int :=
      if n ≥ 0 then (p, (q : Int) * ((2 ^ n.toNat : Nat) : Int))
      else (p * ((2 ^ (-n).toNat : Nat) : Int), q)
    let (p', n) : Int × Int := if p'.natAbs ≥ q' then (p', n) else (p' * 2, n - 1)
    -- If we divided p' by q' now, the resulting quotient would have one significant digit.
    let p' := p' * ((2 ^ 54 : Nat) : Int)
    -- Euclidean division of p' by q'
    let quo := Int.ediv p' q'
    let rem := Int.emod p' q'
    if n ≤ -1080 then
      -- The end result is +0.0 or -0.0 (depending on negat)
      ldexp_bits (int_to_float_bits negat) (-1080)
    else
      let offset : Int :=
        if n ≤ -1023 then
          -- The end result will be subnormal, add an offset to make the rounding happen directly at the place
          -- where it should happen.
          negat * ((2 ^ (55 + (-1023 - n)).toNat : Nat) : Int)
        else 0
      let quo := offset + quo
      let quo := if rem == 0 then quo else logor_one quo   -- round to odd
      let f := z_to_float_bits quo
      -- The subtraction that comes next is exact
      let f := fsub_bits f (z_to_float_bits offset)
      ldexp_bits f (n - 54)

/-- q.ml:204 `Q.to_float` (patterns): `0/1 → 0.0`, `1/0 → infinity`, `-1/0 → neg_infinity`, `0/0 → nan`. The
classification is q.ml's `classify` (`Util.Zarith.Q.classify`). -/
def q_to_float_bits (x : Q) : Nat :=
  if x.den == 0 then
    if x.num > 0 then inf_bits else if x.num < 0 then inf_bits + sign_bit else nan_bits
  else if x.num == 0 then 0
  else q_to_float_nzero_bits x.num x.den

/-- `Q.to_float` (Zarith 1.14; correctly rounded to nearest even, including subnormals, except the `+0.0` quirk of the
header). -/
def q_to_float (x : Q) : Float := of_bits (q_to_float_bits x)

/-- q.ml:87 `Q.of_float` (exact): `nan → 0/0`, `inf → 1/0`, `-inf → -1/0`, `±0.0 → 0/1`; otherwise the reduced
fraction of the exact binary value (`frexp`/`ldexp m 53`/`make_real`: the denominator is a power of two, so the
reduction only removes factors 2). On the pattern. -/
def q_of_float_bits (b : Nat) : Q :=
  if !is_finite_bits b then
    if frac_field b != 0 then ⟨0, 0⟩ else if neg_bits b then ⟨-1, 0⟩ else ⟨1, 0⟩
  else
    let (neg, m, e) := decode_bits b
    let n : Int := if neg then -(m : Int) else m
    if m == 0 then ⟨0, 1⟩
    else if e ≥ 0 then ⟨n * ((2 ^ e.toNat : Nat) : Int), 1⟩
    else
      -- make_real n (2^-e): divide both by 2^min(v2(m), -e)
      let k := Nat.min (twos m) (-e).toNat
      ⟨n / ((2 ^ k : Nat) : Int), 2 ^ ((-e).toNat - k)⟩
where
  /-- 2-adic valuation of a positive `Nat` (structural on a fuel bound; `m < 2^53` here, so 64 steps suffice). -/
  twos (m : Nat) : Nat := go m 64
  go (m : Nat) : Nat → Nat
    | 0 => 0
    | fuel + 1 => if m ≠ 0 ∧ m % 2 = 0 then go (m / 2) fuel + 1 else 0

/-- `Q.of_float` (Zarith 1.14, exact). -/
def q_of_float (d : Float) : Q := q_of_float_bits (to_bits d)

/-- `Z.of_float` (`ml_z_of_float`: truncation towards zero; `none` = `Z.Overflow` on NaN and infinities). -/
def z_of_float_bits (b : Nat) : Option Int :=
  if !is_finite_bits b then none
  else
    let (neg, m, e) := decode_bits b
    let a : Nat := if e ≥ 0 then m * 2 ^ e.toNat else m / 2 ^ (-e).toNat
    some (if neg then -(a : Int) else (a : Int))

def z_of_float (f : Float) : Option Int := z_of_float_bits (to_bits f)

/-! ## `Printf "%.<p>g"` (glibc) and `string_of_float` -/

/-- Number of decimal digits of `n` (`1` for `0`). -/
def ndigits (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- `num/den ≥ 10^x`. -/
def ge_pow10 (num den : Nat) (x : Int) : Bool :=
  if x ≥ 0 then decide (num ≥ den * 10 ^ x.toNat) else decide (num * 10 ^ (-x).toNat ≥ den)

/-- Drop trailing `'0'`s. -/
def strip_zeros (l : List Char) : List Char := (l.reverse.dropWhile (· == '0')).reverse

/-- `'.' :: l` unless `l` is empty (the `%g` rule "no decimal point without fraction digits"). -/
def dot_frac (l : List Char) : List Char := if l.isEmpty then [] else '.' :: l

/-- Exponent part `e+XX` (sign always, at least two digits). -/
def exp_part (x : Int) : List Char :=
  let d := Nat.toDigits 10 x.natAbs
  'e' :: (if x < 0 then '-' else '+') :: (if d.length < 2 then '0' :: d else d)

/-- Significant digits and decimal exponent of a positive rational `num/den` rounded to `p ≥ 1` significant digits
(ties to even): `(ds, X)` with `ds` the `p` digits and `num/den ≈ 0.ds * 10^(X+1)` (C's `X` of 7.21.6.1). -/
def sig_digits (p : Nat) (num den : Nat) : List Char × Int :=
  let x0 : Int := (ndigits num : Int) - (ndigits den : Int)
  let x : Int := if ge_pow10 num den x0 then x0 else x0 - 1
  let k : Int := x - p + 1
  let (a, c) : Nat × Nat := if k ≥ 0 then (num, den * 10 ^ k.toNat) else (num * 10 ^ (-k).toNat, den)
  let q := a / c
  let r := a % c
  let d := if 2 * r > c || (2 * r == c && q % 2 == 1) then q + 1 else q
  let (x, d) := if d == 10 ^ p then (x + 1, 10 ^ (p - 1)) else (x, d)
  (Nat.toDigits 10 d, x)

/-- `%.<p>g` body for a finite nonzero magnitude, given its `p` digits and exponent `x`. -/
def g_body (p : Nat) (ds : List Char) (x : Int) : List Char :=
  if x < p && x ≥ -4 then
    -- style f with precision p - 1 - x
    if x ≥ 0 then ds.take (x.toNat + 1) ++ dot_frac (strip_zeros (ds.drop (x.toNat + 1)))
    else '0' :: dot_frac (strip_zeros (List.replicate (-x - 1).toNat '0' ++ ds))
  else
    -- style e with precision p - 1
    ds.take 1 ++ dot_frac (strip_zeros (ds.drop 1)) ++ exp_part x

/-- glibc `snprintf "%.<prec>g"` on a bit pattern (`-nan` for a NaN with the sign bit set). -/
def format_g_bits (prec : Nat) (b : Nat) : String :=
  let neg := neg_bits b
  if !is_finite_bits b then
    if frac_field b != 0 then (if neg then "-nan" else "nan")
    else if neg then "-inf" else "inf"
  else
    let p := if prec == 0 then 1 else prec
    let (_, m, e) := decode_bits b
    let body : List Char :=
      if m == 0 then ['0']
      else
        let (num, den) : Nat × Nat := if e ≥ 0 then (m * 2 ^ e.toNat, 1) else (m, 2 ^ (-e).toNat)
        let (ds, x) := sig_digits p num den
        g_body p ds x
    String.ofList ((if neg then ['-'] else []) ++ body)

/-- `Printf.sprintf "%.<prec>g" f` (OCaml passes the format to C `snprintf`; see the header for NaN signs). -/
def format_g (prec : Nat) (f : Float) : String := format_g_bits prec (to_bits f)

/-- stdlib.ml:277 `valid_float_lexem`: append `.` if the string has only digits and `-`. -/
def valid_float_lexem (s : String) : String :=
  let rec loop : List Char → String
    | [] => s ++ "."
    | c :: cs => if c.isDigit || c == '-' then loop cs else s
  loop s.toList

/-- stdlib.ml:287 `string_of_float f = valid_float_lexem (format_float "%.12g" f)`. -/
def string_of_float (f : Float) : String := valid_float_lexem (format_g 12 f)

/-! ## Sanity lemmas (no OCaml counterpart) -/

theorem clamp_le (x : Nat) : (if x ≥ inf_bits then inf_bits else x) ≤ inf_bits := by
  split <;> omega

/-- Rounding never produces a NaN pattern (nor sets the sign bit): the magnitude is at most `+infinity`. -/
theorem round_bits_le_inf (num den : Nat) : round_bits num den ≤ inf_bits := by
  unfold round_bits
  split
  · simp [inf_bits]
  · exact clamp_le _

/-- `round_signed_bits` sets the sign bit exactly when asked to (so a negative value never rounds to `+0.0`). -/
theorem neg_bits_round_signed_true (n d : Nat) : neg_bits (round_signed_bits true n d) = true := by
  have := round_bits_le_inf n d
  simp [neg_bits, round_signed_bits]

theorem neg_bits_round_signed_false (n d : Nat) : neg_bits (round_signed_bits false n d) = false := by
  have := round_bits_le_inf n d
  simp [neg_bits, round_signed_bits, sign_bit, inf_bits] at *; omega

/-- `Z.of_float` raises `Z.Overflow` (here `none`) on every infinity and NaN. -/
theorem z_of_float_bits_nonfinite (b : Nat) (h : is_finite_bits b = false) : z_of_float_bits b = none := by
  simp [z_of_float_bits, h]

/-- `valid_float_lexem` only ever appends a `.`. -/
theorem valid_float_lexem_cases (s : String) : valid_float_lexem s = s ∨ valid_float_lexem s = s ++ "." := by
  unfold valid_float_lexem
  generalize s.toList = l
  induction l with
  | nil => simp [valid_float_lexem.loop]
  | cons c cs ih => simp only [valid_float_lexem.loop]; split <;> simp_all

/-- `%.<p>g` of `+0.0` and `-0.0`, for every precision. -/
theorem format_g_bits_zero (p : Nat) : format_g_bits p 0 = "0" := by
  simp [format_g_bits, decode_bits, neg_bits, is_finite_bits, exp_field, frac_field, sign_bit, two52]

theorem format_g_bits_neg_zero (p : Nat) : format_g_bits p sign_bit = "-0" := by
  simp [format_g_bits, decode_bits, neg_bits, is_finite_bits, exp_field, frac_field, sign_bit, two52]

/-- `%.<p>g` of the infinities and of OCaml's `nan`, for every precision. -/
theorem format_g_bits_inf (p : Nat) : format_g_bits p inf_bits = "inf" := by
  simp [format_g_bits, neg_bits, is_finite_bits, exp_field, frac_field, sign_bit, two52, inf_bits]

theorem format_g_bits_neg_inf (p : Nat) : format_g_bits p (inf_bits + sign_bit) = "-inf" := by
  simp [format_g_bits, neg_bits, is_finite_bits, exp_field, frac_field, sign_bit, two52, inf_bits]

theorem format_g_bits_nan (p : Nat) : format_g_bits p nan_bits = "nan" := by
  simp [format_g_bits, neg_bits, is_finite_bits, exp_field, frac_field, sign_bit, two52, nan_bits]

/-- `Z.of_float` never raises on a finite float (together with `z_of_float_bits_nonfinite`:
`Z.Overflow` exactly on infinities and NaNs). -/
theorem z_of_float_bits_finite (b : Nat) (h : is_finite_bits b = true) : (z_of_float_bits b).isSome = true := by
  simp [z_of_float_bits, h]

/-- q.ml `to_float` on the four non-`NZERO` classes. -/
theorem q_to_float_bits_specials :
    q_to_float_bits ⟨0, 1⟩ = 0 ∧ q_to_float_bits ⟨1, 0⟩ = inf_bits ∧
    q_to_float_bits ⟨-1, 0⟩ = inf_bits + sign_bit ∧ q_to_float_bits ⟨0, 0⟩ = nan_bits := by
  decide

/-- q.ml `of_float`: both zeros give `0/1`. -/
theorem q_of_float_bits_zeros : q_of_float_bits 0 = ⟨0, 1⟩ ∧ q_of_float_bits sign_bit = ⟨0, 1⟩ := by
  decide

/-! Kernel-checked table (values printed by OCaml; `decide` / `decide +kernel`, no `native_decide`). -/

example : format_g_bits 17 0x3FB999999999999A = "0.10000000000000001" := by decide   -- 0.1
example : format_g_bits 17 0x4376345785D8A000 = "1e+17" := by decide                 -- 1e17
example : format_g_bits 12 0x3FF0000800000000 = "1.00000762939" := by decide         -- 1 + 2^-17
example : format_g_bits 17 0x3FF0000800000000 = "1.0000076293945312" := by decide    -- exact tie, to even
example : format_g_bits 17 0x3EE4F8B588E368F1 = "1.0000000000000001e-05" := by decide -- 1e-5
example : z_to_float_bits (2^53 + 1) = 0x4340000000000000 := by decide              -- tie to even (down)
example : z_to_float_bits (2^53 + 3) = 0x4340000000000002 := by decide              -- tie to even (up)
example : q_of_float_bits 0x3FB999999999999A = ⟨3602879701896397, 36028797018963968⟩ := by decide
set_option exponentiation.threshold 2000 in
example : q_to_float_bits ⟨3, 2^1076⟩ = 1 := by decide +kernel     -- 4.9406564584124654e-324
-- Zarith quirk reproduced: `-1/2^1076` (correctly rounded: `-0.0`) gives `+0.0` (q.ml offset path).
set_option exponentiation.threshold 2000 in
example : q_to_float_bits ⟨-1, 2^1076⟩ = 0 := by decide +kernel
-- …while the `n <= -1080` shortcut keeps the sign: `-1/2^1100` gives `-0.0`.
set_option exponentiation.threshold 2000 in
example : q_to_float_bits ⟨-1, 2^1100⟩ = sign_bit := by decide +kernel
-- `Z.to_float` of `2^1024 - 2^970`
-- (exact tie between max_float and 2^1024, to even = infinity) and of `-(2^64 + 2^11 + 1)` (negative, sticky bit).
set_option exponentiation.threshold 2000 in
example : z_to_float_bits (2^1024 - 2^970) = inf_bits := by decide +kernel
example : z_to_float_bits (-(2^64 + 2^11 + 1)) = 0xC3F0000000000001 := by decide
example : valid_float_lexem "1e+15" = "1e+15" ∧ valid_float_lexem "-0" = "-0." := by decide

end SpecTec.Util.OCamlFloat
