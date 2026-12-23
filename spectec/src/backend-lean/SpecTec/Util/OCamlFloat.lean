/-
Bit-exact glibc `printf "%.<p>g"` on a double in pure Lean (new support code, no single OCaml file): OCaml's
`Printf.sprintf "%.17g"` of `Render.render_num` and `Xl.NumOps.to_string`. Specification sources:
* OCaml 5.5 `runtime/floats.c:175` (`caml_format_float` = C `snprintf`, `HAS_BROKEN_PRINTF` is not set on Linux);
* glibc `printf` `%.<p>g` (ISO C 7.21.6.1: exact decimal value of the binary double, rounded to nearest with ties to
  even, `%e` style iff `X < -4 ∨ X ≥ P`, trailing zeros and a bare `.` removed, exponent with sign and ≥ 2 digits).
(The Zarith / `string_of_float` conversions of the full port are pruned: see commit 5988846b5.)

Design: every computation is done on the 64-bit IEEE pattern as a `Nat` (`*_bits` functions) with exact `Nat`/`Int`
arithmetic; only the final wrapper converts with `Float.toBits`. No Lean `Float` arithmetic or `Float.toString` (which
is `%f`-like with 6 decimals, `0.100000`) is used, so the results are fully determined by the definitions below.

Deviation
* NaN sign/payload: Lean 4.36's `Float.toBits` canonicalises every NaN to `0x7FF8000000000000`
  (`-(0.0/0.0)` and `Float.ofBits 0xFFF8000000000000` both read back as `7ff8…`). glibc prints a NaN
  with the sign bit set as `-nan` (x86's default NaN, e.g. OCaml `0. /. 0.` or `infinity -. infinity`, is negative), but
  at the `Float` level the port can only ever see positive NaN and prints `nan`. The bits-level functions
  (`format_g_bits`) do print `-nan` for a negative NaN pattern. Not reproducible without changing Lean's `Float`.
-/

namespace SpecTec.Util.OCamlFloat

/-! ## IEEE 754 binary64 patterns (no OCaml counterpart) -/

/-- The sign bit `2^63`. -/
def sign_bit : Nat := 9223372036854775808
/-- `2^52` (the implicit bit). -/
def two52 : Nat := 4503599627370496

/-- Biased exponent field. -/
def exp_field (b : Nat) : Nat := (b / two52) % 2048
/-- Fraction field. -/
def frac_field (b : Nat) : Nat := b % two52
/-- Sign bit set (for patterns `< 2^64`). -/
def neg_bits (b : Nat) : Bool := decide (b ≥ sign_bit)
/-- Not an infinity or a NaN. -/
def is_finite_bits (b : Nat) : Bool := exp_field b != 2047

/-- Exact decomposition of a finite pattern: value `= (-1)^neg * m * 2^e`. -/
def decode_bits (b : Nat) : Bool × Nat × Int :=
  let neg := neg_bits b
  let ex := exp_field b
  let frac := frac_field b
  if ex == 0 then (neg, frac, -1074) else (neg, frac + two52, (ex : Int) - 1075)

/-- `Float` → pattern (NaNs come back canonical, see the header). -/
def to_bits (f : Float) : Nat := f.toBits.toNat

/-! ## `Printf "%.<p>g"` (glibc) -/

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

end SpecTec.Util.OCamlFloat
