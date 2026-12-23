/-
Port of the subset of Zarith 1.14 (`z.ml`, `q.ml`, `caml_z.c`) that `spectec/src` uses (the Lean backend itself only
needs the printing of numbers).

Q ops are a line-by-line port of q.ml; Z ops follow z.ml / caml_z.c (the C primitives are re-implemented on Lean
`Int`). The float-specific primitives at the end of the file (section "Float primitives") delegate to the bit-exact
`Util/OCamlFloat.lean`.

Representation
* `Z.t` is Lean `Int`. OCaml's native `int` (63-bit) is also modelled as `Int`; every Zarith function that converts to
  `int` (`to_int`, `fits_int`) checks the range `[min_int, max_int] = [-2^62, 2^62 - 1]`.
* `Q.t` is `SpecTec.Xl.Num.Q` (`num : Int`, `den : Nat`, see `Xl/Num.lean`), not core `Rat`: Zarith's special values
  `1/0`, `-1/0`, `0/0` are representable. `Q.num` / `Q.den` are the structure fields of `Xl.Num.Q` (OCaml `Q.num`,
  `Q.den`); `Q.den` is a `Nat` because Zarith's denominators are always `≥ 0` (q.ml invariant). The Zarith operations
  live in namespace `SpecTec.Util.Zarith.Q`, so `open SpecTec.Util.Zarith` gives `Z.*` and `Q.*` as in OCaml.
* Exceptions: `Z.Overflow` is `Exn.other "Z.Overflow" ""` (`Printexc.to_string` prints `Z.Overflow`),
  `Division_by_zero` is `Exn.other "Division_by_zero" ""`, `Invalid_argument msg` is `Exn.invalid_argument msg`.
  Functions that cannot raise are pure; the others return `Result`.

Deviations (all unobservable)
* q.ml compares denominators / zeros with physical equality `==` (`x.den == y.den`, `n == Z.zero`). On small
  integers that is value equality; on two equal big denominators that are different heap blocks Zarith takes the
  general branch of `aors` / `compare`, which computes the same normalised result. Here `==` is value equality.
* `q.ml: add/sub` raise `Failure "impossible case"` for `NZERO, NZERO` in the special-value branch; the branch is
  unreachable for every input (a zero denominator never classifies as `NZERO`, lemma `classify_den_zero`), so the pure
  port returns `undef` there.
* `Z.pow`: `ml_z_pow` computes its overflow guard `numbits(base) * e / 64 + 5 > INT_MAX` in C `long`; when the product
  itself overflows (`numbits(base) * e ≥ 2^63`; needs `|base| ≥ 4` since `e < 2^62`) the C code has undefined
  behaviour and then makes GMP abort or exhaust memory. The port raises the guard's `Invalid_argument` in that case too
  (it is what the guard computes without the C overflow). Note the guard itself is observable: `1 ^ 2^40` raises
  `Invalid_argument("Z.pow: risk of overflow in mpz type")` (an OCaml crash, exit 2), although the result is 1.
* Not ported (not used anywhere in spectec/src): `Q.of_string`, `Q.mul_2exp`/`div_2exp`, `Q.of_int32`/… and the other
  Z functions that spectec/src does not use.
-/
import SpecTec.Util.Error
import SpecTec.Xl.Num
import SpecTec.Util.OCamlFloat

namespace SpecTec.Util.Zarith
open SpecTec.Util.Error
open SpecTec.Xl.Num (Q)

/-! ## OCaml `int` range and the exceptions raised by Zarith -/

/-- OCaml `max_int` on 64-bit platforms (63-bit native integers). -/
def max_int : Int := 4611686018427387903
/-- OCaml `min_int` on 64-bit platforms. -/
def min_int : Int := -4611686018427387904

/-- `Z.Overflow` (registered by Zarith; `Printexc.to_string` gives `Z.Overflow`). -/
def overflow : Exn := .other "Z.Overflow" ""
/-- OCaml's `Division_by_zero`. -/
def division_by_zero : Exn := .other "Division_by_zero" ""

/-! ## `Z`: arbitrary-precision integers -/
namespace Z

/-- `Z.t` -/
abbrev t := Int

def of_int (i : Int) : Int := i
def zero : Int := 0
def one : Int := 1
def minus_one : Int := -1

def neg (x : Int) : Int := -x
def abs (x : Int) : Int := (x.natAbs : Int)
def add (x y : Int) : Int := x + y
def sub (x y : Int) : Int := x - y
def mul (x y : Int) : Int := x * y
def succ (x : Int) : Int := x + 1
def pred (x : Int) : Int := x - 1

/-- `Z.sign`: `-1`, `0` or `1`. -/
def sign (x : Int) : Int := x.sign

/-- `Z.compare` (`ml_z_compare` returns `-1`, `0` or `1`). -/
def compare (x y : Int) : Int := if x < y then -1 else if x = y then 0 else 1
def equal (x y : Int) : Bool := x == y
def leq (x y : Int) : Bool := decide (x ≤ y)
def geq (x y : Int) : Bool := decide (x ≥ y)
def lt (x y : Int) : Bool := decide (x < y)
def gt (x y : Int) : Bool := decide (x > y)
def min (a b : Int) : Int := if compare a b ≤ 0 then a else b
def max (a b : Int) : Int := if compare a b ≥ 0 then a else b

/-- `Z.div`: division truncated towards zero; raises `Division_by_zero`. -/
def div (x y : Int) : Result Int := if y == 0 then throw division_by_zero else pure (x.tdiv y)
/-- `Z.rem`: remainder of the truncated division (sign of the dividend); raises `Division_by_zero`. -/
def rem (x y : Int) : Result Int := if y == 0 then throw division_by_zero else pure (x.tmod y)
/-- `Z.div_rem`. -/
def div_rem (x y : Int) : Result (Int × Int) :=
  if y == 0 then throw division_by_zero else pure (x.tdiv y, x.tmod y)

/-- `Z.gcd` (non-negative). -/
def gcd (x y : Int) : Int := (Int.gcd x y : Int)

/-- `Z.numbits`: number of significant bits of `|x|` (`0` for `0`). -/
def numbits (x : Int) : Nat := if x = 0 then 0 else x.natAbs.log2 + 1

/-- `Z.fits_int`. -/
def fits_int (x : Int) : Bool := decide (min_int ≤ x ∧ x ≤ max_int)
/-- `Z.to_int`: raises `Z.Overflow` outside the OCaml `int` range. -/
def to_int (x : Int) : Result Int := if fits_int x then pure x else throw overflow

/-- `Z.to_int32` (`Z.Overflow` outside `[-2^31, 2^31)`). -/
def to_int32 (x : Int) : Result Int32 :=
  if -2147483648 ≤ x ∧ x < 2147483648 then pure (Int32.ofInt x) else throw overflow
/-- `Z.to_int32_unsigned`: `x ∈ [0, 2^32)`, returned as the int32 with the same bits. -/
def to_int32_unsigned (x : Int) : Result Int32 :=
  if 0 ≤ x ∧ x < 4294967296 then pure (Int32.ofInt x) else throw overflow
/-- `Z.to_int64` (`Z.Overflow` outside `[-2^63, 2^63)`). -/
def to_int64 (x : Int) : Result Int64 :=
  if -9223372036854775808 ≤ x ∧ x < 9223372036854775808 then pure (Int64.ofInt x) else throw overflow
/-- `Z.to_int64_unsigned`: `x ∈ [0, 2^64)`, returned as the int64 with the same bits. -/
def to_int64_unsigned (x : Int) : Result Int64 :=
  if 0 ≤ x ∧ x < 18446744073709551616 then pure (Int64.ofInt x) else throw overflow
/-- `Z.of_int32_unsigned` (`logand (of_int32 x) (2^32 - 1)`). -/
def of_int32_unsigned (x : Int32) : Int := x.toInt % 4294967296
/-- `Z.of_int64_unsigned` (`logand (of_int64 x) (2^64 - 1)`). -/
def of_int64_unsigned (x : Int64) : Int := x.toInt % 18446744073709551616

/-- `Z.pow base e` (`ml_z_pow`): `Invalid_argument` for a negative exponent, and when GMP's size estimate
`numbits(base) * e / 64 + 5` exceeds C `INT_MAX` (see the file header for the C-overflow corner). -/
def pow (base : Int) (e : Int) : Result Int :=
  if e < 0 then invalid_arg "Z.pow: exponent must be nonnegative"
  else if numbits base * e.toNat / 64 + 5 > 2147483647 then invalid_arg "Z.pow: risk of overflow in mpz type"
  else pure (base ^ e.toNat)

/-- `Z.shift_left x n` (`Invalid_argument` for `n < 0`). -/
def shift_left (x : Int) (n : Int) : Result Int :=
  if n < 0 then invalid_arg "Z.shift_left: count argument must be positive" else pure (x <<< n.toNat)
/-- `Z.shift_right x n`: arithmetic shift (rounds towards minus infinity). -/
def shift_right (x : Int) (n : Int) : Result Int :=
  if n < 0 then invalid_arg "Z.shift_right: count argument must be positive" else pure (x >>> n.toNat)

/-- `Z.logand` (two's complement; `Int.negSucc a` is `lnot a`). -/
def logand : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a ^^^ (a &&& b))          -- a land (lnot b)
  | .negSucc a, .ofNat b => .ofNat (b ^^^ (b &&& a))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)              -- lnot (a lor b)
/-- `Z.logor`. -/
def logor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b ^^^ (b &&& a))        -- lnot (b land (lnot a))
  | .negSucc a, .ofNat b => .negSucc (a ^^^ (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)              -- lnot (a land b)
/-- `Z.logxor`. -/
def logxor : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)
  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)
  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)
  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)
/-- `Z.lognot`. -/
def lognot (x : Int) : Int := -x - 1

/-- `Z.to_string` (= `Z.format "%d"`). -/
def to_string (x : Int) : String := toString x

/-! ### `Z.format` (`ml_z_format`): `[%]* [#0- +]* [0-9]* (i|d|u|b|o|x|X)`; characters after the conversion are
ignored. -/

/-- Parsed flags of a `Z.format` string (no OCaml counterpart: the C locals of `ml_z_format`). -/
structure FormatFlags where
  alt : Bool := false
  pad : Char := ' '
  dir : Bool := false
  sign : Option Char := none

def format_flags (fl : FormatFlags) : List Char → FormatFlags × List Char
  | '#' :: cs => format_flags { fl with alt := true } cs
  | '0' :: cs => format_flags { fl with pad := '0' } cs
  | '-' :: cs => format_flags { fl with dir := true } cs
  | ' ' :: cs => format_flags { fl with sign := some ' ' } cs
  | '+' :: cs => format_flags { fl with sign := some '+' } cs
  | cs => (fl, cs)

def format_width (w : Nat) : List Char → Nat × List Char
  | c :: cs => if '0' ≤ c ∧ c ≤ '9' then format_width (10 * w + (c.toNat - '0'.toNat)) cs else (w, c :: cs)
  | [] => (w, [])

/-- `Z.format fmt x` (`Invalid_argument "Z.format: invalid format"` for an unknown conversion). -/
def format (fmt : String) (x : Int) : Result String := do
  let cs := fmt.toList.dropWhile (· == '%')
  let (fl, cs) := format_flags {} cs
  let sign := if x < 0 then some '-' else fl.sign
  let (width, cs) := format_width 0 cs
  let (base, lower, pfx) ← match cs.head? with
    | some 'i' | some 'd' | some 'u' => pure (10, false, "")
    | some 'b' => pure (2, false, if fl.alt then "0b" else "")
    | some 'o' => pure (8, false, if fl.alt then "0o" else "")
    | some 'x' => pure (16, true, if fl.alt then "0x" else "")
    | some 'X' => pure (16, false, if fl.alt then "0X" else "")
    | _ => invalid_arg "Z.format: invalid format"
  let pad := if fl.dir then ' ' else fl.pad
  let digits := (Nat.toDigits base x.natAbs).map (fun c => if lower then c else OCaml_upper c)
  let signs : List Char := match sign with | some c => [c] | none => []
  if pad == ' ' then
    let body := signs ++ pfx.toList ++ digits
    let fill := List.replicate (width - body.length) ' '
    if fl.dir then pure (String.ofList (body ++ fill))       -- left alignment
    else pure (String.ofList (fill ++ body))                  -- right alignment, space padding
  else
    -- right alignment, non-space padding: pad the digits to `width - |prefix| - |sign|`
    let w := width - (pfx.length + signs.length)
    pure (String.ofList (signs ++ pfx.toList ++ List.replicate (w - digits.length) pad ++ digits))
where
  OCaml_upper (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'f' then Char.ofNat (c.toNat - 32) else c

/-! ### `Z.of_string` (`ml_z_of_substring_base` with base 0) -/

/-- Digit value of a character in `ml_z_of_substring_base` (`0-9`, `a-f`, `A-F`). -/
def digit_value (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The digit loop of `ml_z_of_substring_base`: underscores are skipped, any other non-digit or a digit `≥ base`
raises. -/
def of_digits (base : Nat) (acc : Nat) : List Char → Result Nat
  | [] => pure acc
  | '_' :: cs => of_digits base acc cs
  | c :: cs =>
    match digit_value c with
    | some d => if d ≥ base then invalid_arg "Z.of_substring_base: invalid digit" else of_digits base (acc * base + d) cs
    | none => invalid_arg "Z.of_substring_base: invalid digit"

/-- `Z.of_substring_base base` on a whole string (`base = 0`: auto-detect `0x`/`0o`/`0b`). Optional sign `-` then
optional `+`; base prefix; no leading underscore; leading zeros and underscores skipped; empty rest = 0
(so `"-"`, `"+"`, `"0x"`, `""` are 0). -/
def of_string_base (base : Nat) (s : String) : Result Int := do
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | _ => (false, cs)
  let cs := match cs with | '+' :: r => r | _ => cs
  let (base, cs) :=
    if base == 0 then
      match cs with
      | '0' :: c :: r =>
        if c == 'o' || c == 'O' then (8, r)
        else if c == 'x' || c == 'X' then (16, r)
        else if c == 'b' || c == 'B' then (2, r)
        else (10, cs)
      | _ => (10, cs)
    else (base, cs)
  if base < 2 || base > 16 then invalid_arg "Z.of_substring_base: base must be between 2 and 16"
  if cs.head? == some '_' then invalid_arg "Z.of_substring_base: invalid digit"
  let cs := cs.dropWhile (fun c => c == '0' || c == '_')
  let n ← of_digits base 0 cs
  pure (if neg then -(n : Int) else (n : Int))

/-- `Z.of_string` (decimal, or `0x`/`0o`/`0b` prefixed; underscores allowed after the first digit). -/
def of_string (s : String) : Result Int := of_string_base 0 s

end Z

/-! ## `Q`: rationals with the special values `1/0`, `-1/0`, `0/0` (port of q.ml) -/
namespace Q

/-- `mk n d`: build without normalising (q.ml `mk`; internal to q.ml, hence `private` here: it would otherwise be
ambiguous with the structure constructor `Xl.Num.Q.mk`, which means the same). -/
private def mk (n : Int) (d : Nat) : Q := { num := n, den := d }

/-- `make_real n d`: make and normalise `n/d`, assuming `d > 0`. -/
def make_real (n : Int) (d : Nat) : Q :=
  if n == 0 || d == 1 then mk n 1
  else
    let g := Int.gcd n d
    if g == 1 then mk n d
    else mk (n / (g : Int)) (d / g)    -- Z.divexact

/-- `make n d`: make and normalise any fraction (`d = 0` gives `1/0`, `-1/0` or `0/0` by the sign of `n`). -/
def make (n d : Int) : Q :=
  let sd := Z.sign d
  if sd == 0 then mk (Z.sign n) 0 else
  if sd > 0 then make_real n d.toNat else
    make_real (Z.neg n) (Z.neg d).toNat

/-- `of_bigint n` = `n/1`. -/
def of_bigint (n : Int) : Q := mk n 1
def of_int (n : Int) : Q := of_bigint n
def of_ints (n d : Int) : Q := make n d

def zero : Q := of_bigint Z.zero
def one : Q := of_bigint Z.one
def minus_one : Q := of_bigint Z.minus_one
/-- `1/0` -/
def inf : Q := mk Z.one 0
/-- `-1/0` -/
def minus_inf : Q := mk Z.minus_one 0
/-- `0/0` -/
def undef : Q := mk Z.zero 0

/-- q.ml `kind`. -/
inductive Kind
  | ZERO   -- 0
  | INF    -- 1/0
  | MINF   -- -1/0
  | UNDEF  -- 0/0
  | NZERO  -- non-special, non-0
  deriving DecidableEq, Repr, Inhabited

def classify (n : Q) : Kind :=
  if n.den == 0 then
    let s := Z.sign n.num
    if s == 1 then .INF else if s == -1 then .MINF else .UNDEF
  else if n.num == 0 then .ZERO else .NZERO

def is_real (n : Q) : Bool := n.den != 0

/-- `sign undef = 0`, `sign inf = 1`, `sign -inf = -1`. -/
def sign (x : Q) : Int := Z.sign x.num

/-- `Q.equal` (`Q.(=)`): structural, but `undef` is equal to nothing. NOT OCaml's polymorphic `=` (which is the
derived `==` on `Q`, under which `0/0 = 0/0`). -/
def equal (x y : Q) : Bool := Z.equal x.num y.num && x.den == y.den && classify x != .UNDEF

/-- `Q.compare` (a total order with `undef` smallest; returns `-1`, `0` or `1`). -/
def compare (x y : Q) : Int :=
  match classify x, classify y with
  | .UNDEF, .UNDEF | .INF, .INF | .MINF, .MINF => 0
  | .UNDEF, _ => -1
  | _, .UNDEF => 1
  | .MINF, _ | _, .INF => -1
  | .INF, _ | _, .MINF => 1
  | _, _ =>
    if x.den == y.den then Z.compare x.num y.num
    else Z.compare (Z.mul x.num y.den) (Z.mul y.num x.den)

def min (a b : Q) : Q := if compare a b ≤ 0 then a else b
def max (a b : Q) : Q := if compare a b ≥ 0 then a else b

/-- `Q.leq` (`Q.(<=)`): false whenever `undef` is involved. -/
def leq (x y : Q) : Bool :=
  match classify x, classify y with
  | .UNDEF, _ | _, .UNDEF => false
  | .MINF, _ | _, .INF => true
  | .INF, _ | _, .MINF => false
  | _, _ =>
    if x.den == y.den then Z.leq x.num y.num
    else Z.leq (Z.mul x.num y.den) (Z.mul y.num x.den)

/-- `Q.lt` (`Q.(<)`): false whenever `undef` is involved. -/
def lt (x y : Q) : Bool :=
  match classify x, classify y with
  | .UNDEF, _ | _, .UNDEF => false
  | .INF, _ | _, .MINF => false
  | .MINF, _ | _, .INF => true
  | _, _ =>
    if x.den == y.den then Z.lt x.num y.num
    else Z.lt (Z.mul x.num y.den) (Z.mul y.num x.den)

def geq (x y : Q) : Bool := leq y x
def gt (x y : Q) : Bool := lt y x
/-- `Q.(<>)` = `not (equal a b)`. -/
def ne (a b : Q) : Bool := !equal a b

/-- `Q.to_string`: `"undef"`, `"+inf"`, `"-inf"`, `"0"`, `"n"` for integers, else `"n/d"`. -/
def to_string (n : Q) : String :=
  match classify n with
  | .UNDEF => "undef"
  | .INF => "+inf"
  | .MINF => "-inf"
  | .ZERO => "0"
  | .NZERO =>
    if Z.equal n.den Z.one then Z.to_string n.num
    else Z.to_string n.num ++ "/" ++ Z.to_string n.den

/-- `Q.to_bigint` (truncation; `Division_by_zero` on the special values). -/
def to_bigint (x : Q) : Result Int := Z.div x.num x.den
def to_int (x : Q) : Result Int := do Z.to_int (← to_bigint x)

/-- `neg undef = undef`, `neg inf = -inf`, `neg -inf = inf`. -/
def neg (x : Q) : Q := mk (Z.neg x.num) x.den

theorem neg_num (x : Q) : (neg x).num = -x.num := rfl
theorem neg_den (x : Q) : (neg x).den = x.den := rfl
/-- `abs undef = undef`, `abs inf = abs -inf = inf`. -/
def abs (x : Q) : Q := mk (Z.abs x.num) x.den

/-- Addition or subtraction (`zaors`) of finite numbers. -/
def aors (zaors : Int → Int → Int) (x y : Q) : Q :=
  if x.den == y.den then make_real (zaors x.num y.num) x.den
  else make_real (zaors (Z.mul x.num y.den) (Z.mul y.num x.den)) (x.den * y.den)

/-- `undef + x = x + undef = undef`, `inf + -inf = undef`, `inf + x = inf`, `-inf + x = -inf`. -/
def add (x y : Q) : Q :=
  if x.den == 0 || y.den == 0 then
    match classify x, classify y with
    | .ZERO, _ => y
    | _, .ZERO => x
    | .UNDEF, _ | _, .UNDEF => undef
    | .INF, .MINF | .MINF, .INF => undef
    | .INF, _ | _, .INF => inf
    | .MINF, _ | _, .MINF => minus_inf
    | .NZERO, .NZERO => undef   -- OCaml: failwith "impossible case" (unreachable, see `classify_den_zero`)
  else aors Z.add x y

/-- `sub x y = add x (neg y)`. -/
def sub (x y : Q) : Q :=
  if x.den == 0 || y.den == 0 then
    match classify x, classify y with
    | .ZERO, _ => neg y
    | _, .ZERO => x
    | .UNDEF, _ | _, .UNDEF => undef
    | .INF, .INF | .MINF, .MINF => undef
    | .INF, _ | _, .MINF => inf
    | .MINF, _ | _, .INF => minus_inf
    | .NZERO, .NZERO => undef   -- OCaml: failwith "impossible case" (unreachable, see `classify_den_zero`)
  else aors Z.sub x y

/-- `undef * x = undef`, `0 * inf = undef`, `inf * x = sign x * inf`. -/
def mul (x y : Q) : Q :=
  if x.den == 0 || y.den == 0 then mk (Z.sign x.num * Z.sign y.num) 0
  else make_real (Z.mul x.num y.num) (x.den * y.den)

/-- `1 / undef = undef`, `1 / inf = 1 / -inf = 0`, `1 / 0 = inf`. -/
def inv (x : Q) : Q :=
  let s := Z.sign x.num
  if s == 1 then mk x.den x.num.toNat
  else if s == -1 then mk (Z.neg x.den) (Z.neg x.num).toNat
  else if x.den == 0 then undef else inf

/-- `div x y = mul x (inv y)` up to the representation of `inv` (q.ml builds the reciprocal with `mk`). -/
def div (x y : Q) : Q :=
  if Z.sign y.num ≥ 0 then mul x (mk y.den y.num.toNat)
  else mul x (mk (Z.neg y.den) (Z.neg y.num).toNat)

end Q

/-! ## Float primitives

Bit-exact ports live in `Util/OCamlFloat.lean` (exact `Nat`/`Int` arithmetic on the IEEE bit pattern, literal ports of
Zarith's `Z.to_float` / `Q.to_float` algorithms, glibc `%.<p>g`); this section keeps the signatures used by `Xl.NumOps`
(`Num.to_string`) and the backends.
Only known deviation: Lean 4.36's `Float` canonicalises NaNs, so OCaml's `-nan` (a NaN with the sign bit set) prints as
`nan` here (see `Util/OCamlFloat.lean`). -/

/-- Exact decomposition of a finite float: `|f| = m * 2^e` (no OCaml counterpart). -/
def float_decode (f : Float) : Bool × Nat × Int := OCamlFloat.float_decode f

namespace Z
/-- `Z.to_float` (z.ml:423; correctly rounded to nearest even, `|x| ≥ 2^1024 - 2^970` gives an infinity). -/
def to_float (x : Int) : Float := OCamlFloat.z_to_float x

/-- `Z.of_float`: truncation towards zero; `Z.Overflow` on nan and infinities. -/
def of_float (f : Float) : Result Int :=
  match OCamlFloat.z_of_float f with
  | some z => pure z
  | none => throw overflow
end Z

namespace Q
/-- `Q.of_float` (q.ml:87, exact): `nan -> 0/0`, `inf -> 1/0`, `-inf -> -1/0`. -/
def of_float (d : Float) : Q := OCamlFloat.q_of_float d

/-- `Q.to_float` (q.ml:204; correctly rounded, except Zarith's `+0.0` for negative values that underflow on the
subnormal path, reproduced: see `Util/OCamlFloat.lean`). -/
def to_float (x : Q) : Float := OCamlFloat.q_to_float x
end Q

/-- `Printf.sprintf "%.<prec>g"` (C `snprintf`, glibc). -/
def format_g (prec : Nat) (f : Float) : String := OCamlFloat.format_g prec f

/-- `Stdlib.string_of_float` (`valid_float_lexem (format_float "%.12g" f)`). -/
def string_of_float (f : Float) : String := OCamlFloat.string_of_float f

/-! ## Sanity lemmas -/

namespace Q

/-- Zarith's normal form (q.ml invariants): `den = 0` only for `1/0`, `-1/0`, `0/0`; otherwise the fraction is reduced
(which also forces `den = 1` when `num = 0`). (no OCaml counterpart) -/
def normal (q : Q) : Prop :=
  (q.den = 0 → q.num = -1 ∨ q.num = 0 ∨ q.num = 1) ∧ (q.den ≠ 0 → Nat.gcd q.num.natAbs q.den = 1)

instance (q : Q) : Decidable (normal q) := by unfold normal; infer_instance

theorem sign_cases (x : Int) : Z.sign x = -1 ∨ Z.sign x = 0 ∨ Z.sign x = 1 := by
  unfold Z.sign; rcases x with (_ | _) | _ <;> simp [Int.sign]

theorem mk_den_zero_normal (n : Int) (h : n = -1 ∨ n = 0 ∨ n = 1) : normal (mk n 0) := by
  simp [normal, mk, h]

theorem make_real_normal (n : Int) (d : Nat) (hd : 0 < d) : normal (make_real n d) := by
  unfold make_real
  by_cases h1 : (n == 0 || d == 1) = true
  · simp only [h1, ite_true]; simp [normal, mk]
  · simp only [h1, ite_false, Bool.false_eq_true]
    by_cases h2 : (Int.gcd n d == 1) = true
    · simp only [h2, ite_true]
      simp only [beq_iff_eq] at h2
      refine ⟨fun h => absurd h (Nat.ne_of_gt hd), fun _ => ?_⟩
      simpa [mk, Int.gcd_eq_natAbs_gcd_natAbs] using h2
    · simp only [h2, ite_false, Bool.false_eq_true]
      have hg : Int.gcd n d = Nat.gcd n.natAbs d := by simp [Int.gcd_eq_natAbs_gcd_natAbs]
      have hdvd : ((Int.gcd n d : Nat) : Int) ∣ n := Int.gcd_dvd_left _ _
      have hpos : 0 < d / Nat.gcd n.natAbs d := Nat.div_gcd_pos_of_pos_right _ hd
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · simp only [mk, hg] at h; omega
      · simp only [mk]
        rw [Int.natAbs_ediv_of_dvd hdvd]
        simp only [Int.natAbs_natCast, hg]
        exact Nat.gcd_div_gcd_div_gcd_of_pos_right hd

theorem make_normal (n d : Int) : normal (make n d) := by
  unfold make
  by_cases h0 : (Z.sign d == 0) = true
  · simp only [h0, ite_true]; exact mk_den_zero_normal _ (sign_cases n)
  · simp only [h0, ite_false, Bool.false_eq_true]
    simp only [beq_iff_eq] at h0
    have hs := sign_cases d
    unfold Z.sign at h0 hs ⊢
    split
    · apply make_real_normal
      rcases d with (_ | d) | d <;> simp_all [Int.sign]
    · apply make_real_normal
      rcases d with (_ | d) | d <;> simp_all [Int.sign, Z.neg] <;> omega

theorem of_bigint_normal (n : Int) : normal (of_bigint n) := by simp [normal, of_bigint, mk]
theorem zero_normal : normal zero := of_bigint_normal _
theorem one_normal : normal one := of_bigint_normal _
theorem minus_one_normal : normal minus_one := of_bigint_normal _
theorem inf_normal : normal inf := by simp [normal, inf, mk, Z.one]
theorem minus_inf_normal : normal minus_inf := by simp [normal, minus_inf, mk, Z.minus_one]
theorem undef_normal : normal undef := by simp [normal, undef, mk, Z.zero]

theorem neg_normal (x : Q) (h : normal x) : normal (neg x) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [neg, mk, Z.neg] at hd ⊢; rcases h1 hd with h | h | h <;> simp [h]
  · simp only [neg, mk, Z.neg, Int.natAbs_neg] at hd ⊢; exact h2 hd

theorem abs_normal (x : Q) (h : normal x) : normal (abs x) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [abs, mk, Z.abs] at hd ⊢; rcases h1 hd with h | h | h <;> simp [h]
  · simp only [abs, mk, Z.abs, Int.natAbs_natCast] at hd ⊢; exact h2 hd

/-- The `failwith "impossible case"` arms of `add`/`sub` are unreachable: a zero denominator never classifies as
`NZERO`. -/
theorem classify_den_zero (x : Q) (h : x.den = 0) : classify x ≠ .NZERO := by
  unfold classify; simp only [h, beq_self_eq_true, ite_true]
  repeat' split
  all_goals simp

theorem aors_normal (f : Int → Int → Int) (x y : Q) (hx : x.den ≠ 0) (hy : y.den ≠ 0) :
    normal (aors f x y) := by
  unfold aors
  split
  · exact make_real_normal _ _ (Nat.pos_of_ne_zero hx)
  · exact make_real_normal _ _ (Nat.mul_pos (Nat.pos_of_ne_zero hx) (Nat.pos_of_ne_zero hy))

theorem add_normal (x y : Q) (hx : normal x) (hy : normal y) : normal (add x y) := by
  unfold add
  split
  · split <;> first | assumption | exact undef_normal | exact inf_normal | exact minus_inf_normal
  · rename_i h; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact aors_normal _ _ _ h.1 h.2

theorem sub_normal (x y : Q) (hx : normal x) (hy : normal y) : normal (sub x y) := by
  unfold sub
  split
  · split <;> first | assumption | exact neg_normal _ hy | exact undef_normal | exact inf_normal | exact minus_inf_normal
  · rename_i h; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact aors_normal _ _ _ h.1 h.2

/-- `mul` normalises even non-normal inputs. -/
theorem mul_normal (x y : Q) : normal (mul x y) := by
  unfold mul
  split
  · apply mk_den_zero_normal
    rcases sign_cases x.num with h | h | h <;> rcases sign_cases y.num with h' | h' | h' <;> simp [h, h']
  · rename_i h; simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    exact make_real_normal _ _ (Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2))

/-- `div` normalises even non-normal inputs. -/
theorem div_normal (x y : Q) : normal (div x y) := by
  unfold div; split <;> exact mul_normal _ _

theorem add_of_bigint (a b : Int) : add (of_bigint a) (of_bigint b) = of_bigint (a + b) := by
  simp [add, of_bigint, mk, aors, make_real, Z.add]

theorem mul_of_bigint (a b : Int) : mul (of_bigint a) (of_bigint b) = of_bigint (a * b) := by
  simp [mul, of_bigint, mk, make_real, Z.mul]

theorem inv_normal (x : Q) (h : normal x) : normal (inv x) := by
  obtain ⟨h1, h2⟩ := h
  rcases x with ⟨num, den⟩
  simp only at h1 h2
  by_cases hd : den = 0
  · subst hd
    rcases h1 rfl with rfl | rfl | rfl <;> decide
  · have g := h2 hd
    rcases num with (_ | n) | n
    · have : den = 1 := by simpa using g
      subst this; decide
    · have e : inv ⟨Int.ofNat (n + 1), den⟩ = mk den (n + 1) := by
        simp [inv, Z.sign, Int.sign]
      rw [e]
      refine ⟨fun h => by simp [mk] at h, fun _ => ?_⟩
      simp only [mk, Int.natAbs_natCast]; rw [Nat.gcd_comm]; exact g
    · have e : inv ⟨Int.negSucc n, den⟩ = mk (-(den : Int)) (n + 1) := by
        simp [inv, Z.sign, Int.sign, Z.neg]
      rw [e]
      refine ⟨fun h => by simp [mk] at h, fun _ => ?_⟩
      simp only [mk, Int.natAbs_neg, Int.natAbs_natCast]; rw [Nat.gcd_comm]; exact g

/-- On normal values `Q.equal` is structural equality, except that `undef` equals nothing. -/
theorem equal_iff (x y : Q) : equal x y = true ↔ x = y ∧ classify x ≠ .UNDEF := by
  simp only [equal, Z.equal, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by cases x; cases y; simp_all, h3⟩
  · rintro ⟨rfl, h3⟩; exact ⟨⟨rfl, rfl⟩, h3⟩

theorem lt_undef (x : Q) : lt x undef = false := by
  simp [lt, undef, classify, mk, Z.zero, Z.sign]; split <;> simp_all

theorem undef_lt (x : Q) : lt undef x = false := by
  simp [lt, undef, classify, mk, Z.zero, Z.sign]

theorem leq_undef (x : Q) : leq x undef = false := by
  simp [leq, undef, classify, mk, Z.zero, Z.sign]; split <;> simp_all

theorem undef_leq (x : Q) : leq undef x = false := by
  simp [leq, undef, classify, mk, Z.zero, Z.sign]

/-- On finite values `Q.lt` is the order of the rationals (cross-multiplication). -/
theorem lt_finite (x y : Q) (hx : x.den ≠ 0) (hy : y.den ≠ 0) :
    lt x y = decide (x.num * y.den < y.num * x.den) := by
  have cx : classify x = .ZERO ∨ classify x = .NZERO := by
    unfold classify; simp only [hx, beq_iff_eq, ite_false]; split <;> simp
  have cy : classify y = .ZERO ∨ classify y = .NZERO := by
    unfold classify; simp only [hy, beq_iff_eq, ite_false]; split <;> simp
  unfold lt
  have hy' : (0 : Int) < y.den := by omega
  rcases cx with hcx | hcx <;> rcases cy with hcy | hcy <;> simp only [hcx, hcy] <;>
  · split
    · rename_i h; simp only [beq_iff_eq] at h
      simp only [Z.lt, h, decide_eq_decide]
      exact ⟨fun w => Int.mul_lt_mul_of_pos_right w hy', fun w => Int.lt_of_mul_lt_mul_right w (Int.le_of_lt hy')⟩
    · rfl

/-- On finite values `Q.leq` is the order of the rationals. -/
theorem leq_finite (x y : Q) (hx : x.den ≠ 0) (hy : y.den ≠ 0) :
    leq x y = decide (x.num * y.den ≤ y.num * x.den) := by
  have cx : classify x = .ZERO ∨ classify x = .NZERO := by
    unfold classify; simp only [hx, beq_iff_eq, ite_false]; split <;> simp
  have cy : classify y = .ZERO ∨ classify y = .NZERO := by
    unfold classify; simp only [hy, beq_iff_eq, ite_false]; split <;> simp
  unfold leq
  have hy' : (0 : Int) < y.den := by omega
  rcases cx with hcx | hcx <;> rcases cy with hcy | hcy <;> simp only [hcx, hcy] <;>
  · split
    · rename_i h; simp only [beq_iff_eq] at h
      simp only [Z.leq, h, decide_eq_decide]
      exact ⟨fun w => Int.mul_le_mul_of_nonneg_right w (Int.le_of_lt hy'),
        fun w => Int.le_of_mul_le_mul_right w hy'⟩
    · rfl

/-- On finite values `Q.compare` is `Z.compare` of the cross products. -/
theorem compare_finite (x y : Q) (hx : x.den ≠ 0) (hy : y.den ≠ 0) :
    compare x y = Z.compare (x.num * y.den) (y.num * x.den) := by
  have cx : classify x = .ZERO ∨ classify x = .NZERO := by
    unfold classify; simp only [hx, beq_iff_eq, ite_false]; split <;> simp
  have cy : classify y = .ZERO ∨ classify y = .NZERO := by
    unfold classify; simp only [hy, beq_iff_eq, ite_false]; split <;> simp
  unfold compare
  have hy' : (0 : Int) < y.den := by omega
  rcases cx with hcx | hcx <;> rcases cy with hcy | hcy <;> simp only [hcx, hcy] <;>
  · split
    · rename_i h; simp only [beq_iff_eq] at h
      simp only [Z.compare, h]
      have e1 : x.num < y.num ↔ x.num * y.den < y.num * y.den :=
        ⟨fun w => Int.mul_lt_mul_of_pos_right w hy', fun w => Int.lt_of_mul_lt_mul_right w (Int.le_of_lt hy')⟩
      have e2 : x.num = y.num ↔ x.num * y.den = y.num * y.den :=
        ⟨fun w => by rw [w], fun w => Int.eq_of_mul_eq_mul_right (by omega) w⟩
      by_cases a : x.num < y.num
      · simp [a, e1.mp a]
      · have a' : ¬ x.num * y.den < y.num * y.den := fun w => a (e1.mpr w)
        by_cases b : x.num = y.num
        · simp [b]
        · have b' : ¬ x.num * y.den = y.num * y.den := fun w => b (e2.mpr w)
          simp [a, a', b, b']
    · rfl

/-- `x < 0` implies a negative numerator. -/
theorem lt_zero_num (x : Q) (h : lt x zero = true) : x.num < 0 := by
  rcases x with ⟨num, den⟩
  by_cases hd : den = 0
  · subst hd
    rcases num with (_ | n) | n
    · simp [lt, classify, Z.sign, Int.sign, zero, of_bigint, mk, Z.zero] at h
    · simp [lt, classify, Z.sign, Int.sign, zero, of_bigint, mk, Z.zero] at h
    · exact Int.negSucc_lt_zero n
  · rw [lt_finite _ zero hd (by decide)] at h
    simp [zero, of_bigint, mk, Z.zero] at h; omega

end Q

/-! ### Z -/

example : (Z.format "%04X" 0xabc).toOption = some "0ABC" := by native_decide
example : (Z.format "%X" (-255)).toOption = some "-FF" := by native_decide
example : (Z.of_string "0xFF_FF").toOption = some 65535 := by native_decide
example : (match Z.of_string "_1" with | .error (.invalid_argument m) => m | _ => "") =
    "Z.of_substring_base: invalid digit" := by native_decide
example : Z.logand (-12) 10 = 0 ∧ Z.logor (-12) 10 = -2 ∧ Z.logxor 12 (-10) = -6 := by decide

theorem Z.to_int_ok (x : Int) (h : Z.fits_int x = true) : Z.to_int x = .ok x := by simp [Z.to_int, h]; rfl

theorem Z.pow_ok (b : Int) (k : Nat) (h : Z.numbits b * k / 64 + 5 ≤ 2147483647) :
    Z.pow b k = .ok (b ^ k) := by
  unfold Z.pow
  have h1 : ¬ ((k : Int) < 0) := by omega
  have h2 : ¬ (Z.numbits b * k / 64 + 5 > 2147483647) := by omega
  simp only [h1, ite_false, Int.toNat_natCast]; simp only [h2, ite_false]; rfl

theorem Z.div_ok (x y : Int) (h : y ≠ 0) : Z.div x y = .ok (x.tdiv y) := by simp [Z.div, h]; rfl
theorem Z.rem_ok (x y : Int) (h : y ≠ 0) : Z.rem x y = .ok (x.tmod y) := by simp [Z.rem, h]; rfl

/-- `Z.compare` agrees with Lean's order. -/
theorem Z.compare_neg_iff (x y : Int) : Z.compare x y = -1 ↔ x < y := by
  unfold Z.compare; split <;> (try split) <;> omega

end SpecTec.Util.Zarith
