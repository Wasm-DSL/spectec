/-
General utilities of the backend: the model of OCaml exceptions (`Exn`; the exception monads `Result` and `ResultS`),
OCaml library emulation (`Util.Lib.NonEmptyList`, the `String`/`List`/`Printf` functions that the port needs, with the
OCaml exceptions, and glibc's `%.17g`), termination helpers for the recursive functions over the IL, and the hint-id
strings of the OCaml middle end that the backend tests for. Each part has its own namespace
(`SpecTec.Util.Error`, `SpecTec.Util.Monad`, `SpecTec.Util.Lib`, `SpecTec.Util.OCaml`, `SpecTec.Util.OCamlFloat`,
`SpecTec.Util.Wf`, `SpecTec.Middlend.Hintids`).
-/
import SpecTec.Il.Ast

/-! # Errors and the exception model (OCaml `Util.Error`)

Port of `spectec/src/util/error.ml` / `error.mli`, plus the project-wide model of OCaml exceptions.

OCaml raises exceptions; the Lean port is pure, so every function that can raise returns `Result α := Except Exn α`
(TOTAL code: structural / well-founded recursion) or is generic in `[MonadExcept Exn m]`. Stateful code uses
`ResultS σ` (below; exception layer ABOVE the state, so a caught exception keeps the state): never
`StateT σ Result`.
-/

namespace SpecTec.Util.Error
open SpecTec.Util.Source

/-- The OCaml exceptions that can escape a SpecTec function.
`error` is `Util.Error.Error of region * string` (reported with exit code 1); the others are OCaml runtime exceptions
which the driver reports as "uncaught exception" (exit code 2). Module-specific exceptions used purely for local control
flow are modelled as `Option` / dedicated result types by the module. -/
inductive Exn where
  | error (at_ : Region) (msg : String)
  | failure (msg : String)
  | invalid_argument (msg : String)
  | assert_failure (loc : String)

abbrev Result := Except Exn

def string_of_error (at_ : Region) (msg : String) : String := string_of_region at_ ++ ": " ++ msg

/-- OCaml: `Error.error at category msg` (raises `Error (at, category ^ " error: " ^ msg)`). -/
def error [MonadExcept Exn m] (at_ : Region) (category msg : String) : m α :=
  throw (Exn.error at_ (category ++ " error: " ++ msg))

/-- OCaml: `failwith`. -/
def failwith [MonadExcept Exn m] (msg : String) : m α := throw (Exn.failure msg)
/-- OCaml: `invalid_arg`. -/
def invalid_arg [MonadExcept Exn m] (msg : String) : m α := throw (Exn.invalid_argument msg)
/-- OCaml: `assert false` (pass a short location hint such as `"elab.ml:123"`). -/
def assert_false [MonadExcept Exn m] (loc : String := "") : m α := throw (Exn.assert_failure loc)
/-- OCaml: `assert b`. -/
def assert_ [Monad m] [MonadExcept Exn m] (b : Bool) (loc : String := "") : m Unit :=
  if b then pure () else throw (Exn.assert_failure loc)

/-- OCaml: `print_error at msg` (to stderr). -/
def print_error (at_ : Region) (msg : String) : IO Unit := IO.eprintln (string_of_error at_ msg)
/-- OCaml: `print_warn at msg` (to stderr). -/
def print_warn (at_ : Region) (msg : String) : IO Unit := IO.eprintln (string_of_error at_ ("warning: " ++ msg))

/-- OCaml's `%S`: `String.escaped` (byte-wise: `\"`, `\\`, `\n`, `\t`, `\r`, `\b`, printable ASCII as is, every other
BYTE as `\ddd`) between double quotes. Local copy of `OCaml.Str.escaped` (that module imports this one). -/
def ocaml_quote (s : String) : String :=
  let esc (b : UInt8) : String :=
    let n := b.toNat
    if n == 34 then "\\\"" else if n == 92 then "\\\\" else if n == 10 then "\\n" else if n == 9 then "\\t"
    else if n == 13 then "\\r" else if n == 8 then "\\b"
    else if 32 ≤ n && n ≤ 126 then String.singleton (Char.ofNat n)
    else String.ofList ['\\', Char.ofNat (48 + n / 100), Char.ofNat (48 + n / 10 % 10), Char.ofNat (48 + n % 10)]
  "\"" ++ String.join (s.toUTF8.toList.map esc) ++ "\""

/-- `Printexc.to_string exn`, i.e. the text after `"<argv0>: uncaught exception "` in the driver's last handler
(the last `with` arm of exe-spectec/main.ml; exit code 2, followed by a backtrace that is not reproduced). The driver does NOT use this for
`Error` (it prints `string_of_error`, exit 1).
`assert_failure`: OCaml prints `File "f.ml", line L, characters C-(C+6): Assertion failed`; the port only carries
a location hint, so this line is not byte-comparable. -/
def Exn.to_string : Exn → String
  | .error at_ msg => string_of_error at_ msg
  | .failure msg => "Failure(" ++ ocaml_quote msg ++ ")"
  | .invalid_argument msg => "Invalid_argument(" ++ ocaml_quote msg ++ ")"
  | .assert_failure loc => "Assert_failure(" ++ loc ++ ")"

end SpecTec.Util.Error

/-! # The monad of stateful code

The effect monad of the stateful code of the port (no OCaml counterpart).

OCaml code in SpecTec uses two effects that matter for observable behaviour here:

* exceptions (`Util.Error.Error`, `Failure`, `Invalid_argument`, `assert false`, ...) → `Exn` (above);
* global mutable state that is *never rolled back when an exception is caught* (the usage refs of the backend, ...)
  → an explicit state `σ`.

`ResultS σ α` (`σ → (Except Exn α × σ)`): because the exception layer sits *above* the state layer, `try … catch`
keeps the state changes made before the exception was thrown — exactly OCaml's behaviour for global `ref`s. Do NOT
use `StateT σ (Except Exn)` for code with catch sites: there a caught exception would roll the state back. Code that
can only raise (`Result`) is used from stateful code through the `MonadLift` instance below.
(The possibly non-terminating monads `PartialM` / `PartialS` of the full port are pruned: see commit 5988846b5.)
-/

namespace SpecTec.Util.Monad
open SpecTec.Util.Error

/-- Total, stateful, may throw. State changes survive `try … catch`. -/
abbrev ResultS (σ : Type) := ExceptT Exn (StateM σ)

instance {σ : Type} : MonadLift Result (ResultS σ) := ⟨fun x => ExceptT.mk (pure x)⟩

/-- Run a stateful computation on a component of a bigger state (a lens given by `get`/`set`). -/
def ResultS.zoom {σ τ α : Type} (get : σ → τ) (set : τ → σ → σ) (x : ResultS τ α) : ResultS σ α :=
  ExceptT.mk (fun s => let (r, t) := x.run (get s); (r, set t s))

end SpecTec.Util.Monad

/-! # Non-empty lists (OCaml `Util.Lib.NonEmptyList`)

Port of `spectec/src/util/lib.ml` / `lib.mli` ("Things that should be in the OCaml library..."): only the module
`NonEmptyList`, the part that spectec-lean uses (the rest of the port is pruned: see commit 5988846b5).

The OCaml sub-module `Lib.NonEmptyList` is the namespace `SpecTec.Util.Lib.NonEmptyList`, its type `t` is `T`.
`from_list_unsafe` is generic in the monad (`[Monad m] [MonadExcept Exn m]`, as in `Util.OCaml` below) and raises
exactly the OCaml exception, `Failure "NonEmptyList.from_list_unsafe: empty list"`.
-/

namespace SpecTec.Util.Lib
open SpecTec.Util.Error

/-! ## `module NonEmptyList` -/

namespace NonEmptyList
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α : Type}

/-- OCaml: `type 'a t = {head : 'a; tail : 'a list}` (no printer, neither in util nor in lean_ast.ml). Lean code may
build values directly as `⟨head, tail⟩` where OCaml calls `from_list_unsafe` on a literal non-empty list. -/
structure T (α : Type) where
  head : α
  tail : _root_.List α

/-- OCaml: `from_list_unsafe` (raises `Failure "NonEmptyList.from_list_unsafe: empty list"` on `[]`). -/
def from_list_unsafe (l : _root_.List α) : m (T α) :=
  match l with
  | [] => failwith "NonEmptyList.from_list_unsafe: empty list"
  | head :: tail => pure { head, tail }

def to_list (nel : T α) : _root_.List α := nel.head :: nel.tail

end NonEmptyList

end SpecTec.Util.Lib

/-! # OCaml standard library emulation

OCaml standard-library compatibility helpers (no single OCaml counterpart: `Stdlib.String`, `Stdlib.List`, `Printf`).

Conventions
* Lean 4.36 string API: `String.take`/`drop`/`trim…` return `String.Slice`, `String.Pos` is dependent, `String.mk` is
  deprecated. To stay robust, do string surgery through `s.toList : List Char` / `String.ofList`, or through the helpers
  below. Indices below are CODE-POINT indices; they coincide with OCaml's byte indices on ASCII strings (identifiers,
  file names and all generated names are ASCII). Only `escaped` works on the UTF-8 bytes, as OCaml does.
* OCaml functions that raise get a monadic version that throws the same exception (`Exn.failure "hd"`,
  `Exn.invalid_argument "List.map2"`, …) so that behaviour on bad input is preserved.
* Total OCaml list functions have direct Lean equivalents; use those: `List.rev`→`reverse`, `List.exists`→`any`,
  `List.for_all`→`all`, `List.mem`→`contains` (with the right `BEq`!), `List.concat_map`→`flatMap`,
  `List.filter_map`→`filterMap`, `List.find_opt`→`find?`, `List.assoc_opt`→`lookup`, `List.flatten`/`concat`→`flatten`,
  `List.split`→`unzip`, `List.mapi`→`mapIdx` (argument order differs), `List.fold_left f a l`→`l.foldl f a`,
  `List.fold_right f l a`→`l.foldr f a`, `List.partition`→`partition`, `List.init n f`→`List.ofFn`/`(List.range n).map f`.
-/

namespace SpecTec.Util.OCaml
open SpecTec.Util.Error

/-! ## `Stdlib.String` -/

namespace Str

def split_on_char.go (sep : Char) : List Char → List Char → List String → List String
  | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
  | c :: cs, cur, acc =>
    if c == sep then go sep cs [] (String.ofList cur.reverse :: acc) else go sep cs (c :: cur) acc

/-- `String.split_on_char sep s` (never returns the empty list: `split_on_char ',' "" = [""]`). -/
def split_on_char (sep : Char) (s : String) : List String := split_on_char.go sep s.toList [] []

/-- Three decimal digits, as in OCaml's `\ddd` escapes. -/
def ddd (b : Nat) : String :=
  String.ofList [Char.ofNat (48 + b / 100), Char.ofNat (48 + b / 10 % 10), Char.ofNat (48 + b % 10)]

def escaped_byte (b : UInt8) : String :=
  let n := b.toNat
  if n == 34 then "\\\""
  else if n == 92 then "\\\\"
  else if n == 10 then "\\n"
  else if n == 9 then "\\t"
  else if n == 13 then "\\r"
  else if n == 8 then "\\b"
  else if 32 ≤ n && n ≤ 126 then String.singleton (Char.ofNat n)
  else "\\" ++ ddd n

/-- `String.escaped s`: works on the BYTES of `s` (every byte ≥ 128 or < 32 becomes `\ddd`, except `\n \t \r \b`);
`"` and `\` are backslash-escaped; `'` is not. The result is ASCII. -/
def escaped (s : String) : String := String.join (s.toUTF8.toList.map escaped_byte)

/-- ASCII-only upper-case map, as OCaml's `Char.uppercase_ascii`. -/
def upper_ascii_char (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

end Str

/-! ## `Printf` fragments -/

/-- Left-pad with `c` up to `width` characters (`%5d`, `%02X`, …). For `%5s` on a non-ASCII string OCaml counts
BYTES: use `width - s.utf8ByteSize` there. -/
def pad_left (c : Char) (width : Nat) (s : String) : String :=
  String.ofList (List.replicate (width - s.length) c) ++ s

/-- `Printf.sprintf "%X"` on a non-negative number. -/
def hex_upper (n : Nat) : String := String.ofList ((Nat.toDigits 16 n).map Str.upper_ascii_char)

/-- `Printf.sprintf "%0<width>X"`. -/
def hex_upper_pad (width n : Nat) : String := pad_left '0' width (hex_upper n)

/-! ## `Stdlib.List`, partial functions (monadic, throwing the OCaml exception) -/

namespace Lst
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α β γ : Type}

def hd : List α → m α
  | [] => throw (Exn.failure "hd")
  | x :: _ => pure x

/-- `List.combine` (`Invalid_argument "List.combine"`). -/
def combine : List α → List β → m (List (α × β))
  | [], [] => pure []
  | a :: as, b :: bs => do let r ← combine as bs; pure ((a, b) :: r)
  | _, _ => throw (Exn.invalid_argument "List.combine")

/-- `List.map2 f l1 l2` for an effectful `f`. `f` is applied in list order. OCaml ≥ 5.1 unrolls `map2` by two, which
is observable on unequal lengths: when the common prefix has odd length, `f` is NOT applied to its last pair before
`Invalid_argument "List.map2"` is raised. Same clause structure here. -/
def map2M (f : α → β → m γ) : List α → List β → m (List γ)
  | [], [] => pure []
  | [a1], [b1] => do let r1 ← f a1 b1; pure [r1]
  | a1 :: a2 :: l1, b1 :: b2 :: l2 => do
    let r1 ← f a1 b1
    let r2 ← f a2 b2
    let rs ← map2M f l1 l2
    pure (r1 :: r2 :: rs)
  | _, _ => throw (Exn.invalid_argument "List.map2")

/-- `List.map2` for a pure `f`. -/
def map2 (f : α → β → γ) (l1 : List α) (l2 : List β) : m (List γ) := map2M (fun a b => pure (f a b)) l1 l2

/-- `List.for_all2` (stops at the first `false`, like OCaml's `&&`). -/
def for_all2M (p : α → β → m Bool) : List α → List β → m Bool
  | [], [] => pure true
  | a :: as, b :: bs => do if (← p a b) then for_all2M p as bs else pure false
  | _, _ => throw (Exn.invalid_argument "List.for_all2")

def for_all2 (p : α → β → Bool) (l1 : List α) (l2 : List β) : m Bool := for_all2M (fun a b => pure (p a b)) l1 l2

end Lst

end SpecTec.Util.OCaml

/-! # OCaml's `Printf "%.17g"`

Bit-exact glibc `printf "%.<p>g"` on a double in pure Lean (new support code, no single OCaml file): OCaml's
`Printf.sprintf "%.17g"` of `Render.render_num` and `Xl.Num.to_string` (`Il_print.lean`). Specification sources:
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

/-! # Termination helpers

Termination support for recursive functions over the SpecTec ASTs (no OCaml counterpart).

The EL / IL / AL ASTs are mutual inductives that nest through `List`, `Option` and pairs. Functions over them are
written with well-founded recursion on `sizeOf`:

    mutual
    def subst_exp (s : Subst) : Exp → Exp
      | .mk it at_ note => .mk (subst_exp' s it) at_ (subst_typ s note)
    termination_by e => sizeOf e
    def subst_exp' (s : Subst) : Exp' → Exp'
      | .TupE es => .TupE (es.map (fun e => subst_exp s e))             -- lists: use List.map/flatMap/all/any/foldl/mapM...
      | .OptE eo => .OptE (match eo with | none => none | some e => some (subst_exp s e))   -- options: explicit match
      | .StrE efs => .StrE (efs.map (fun ef => (ef.1, subst_exp s ef.2)))  -- pairs: use projections, NOT `fun (a, e) =>`
      ...
    termination_by e => sizeOf e
    end

Lean's `wf_preprocess` machinery supplies `x ∈ xs` for the list combinators; the lemmas and the `decreasing_trivial`
extension below close the remaining goals for projections of pairs. Rules of thumb:
* destructuring lambdas (`fun (a, e) => …`, `fun ⟨a, e⟩ => …`) lose the membership fact: use `.1` / `.2`;
* `Option.map` / `Option.bind` have no `wf_preprocess` support: use `match`;
* `List.zip`, `List.iteri`-style index juggling, or recursion on freshly built terms need a manual `decreasing_by`.
-/

namespace SpecTec.Util.Wf

theorem sizeOf_snd_lt_of_mem {α β} [SizeOf α] [SizeOf β] {x : α × β} {xs : List (α × β)} (h : x ∈ xs) :
    sizeOf x.2 < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  cases x; simp at this ⊢; omega

/-- For components of nested tuples (`x.2.1`, `x.2.2`, …): chain these with `omega` in a local `decreasing_by`
(`have := sizeOf_snd_lt x; have := sizeOf_fst_lt x.2; omega`). -/
theorem sizeOf_fst_lt {α β} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.1 < sizeOf x := by
  cases x; simp; omega
theorem sizeOf_snd_lt {α β} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.2 < sizeOf x := by
  cases x; simp; omega

end SpecTec.Util.Wf

open SpecTec.Util.Wf in
macro_rules
  | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega))

/-! # Hint ids

The hint-id strings of the OCaml middle end and interpreter that the Lean backend tests for (no OCaml file: in the
OCaml each constant is defined in its own module, given in the doc comments). The strings are byte-exact.

These are copies, not shared with the OCaml: `spectec --lean-il-json` writes the OCaml values in the JSON's
`hint_ids` (`il_json.ml`), and `Main.lean` refuses a JSON whose values differ from these.
-/

namespace SpecTec.Middlend.Hintids

/-- OCaml: `Typefamilyremoval.projection_hint_id`. -/
def projection_hint_id : String := "tf_projection_func"

/-- OCaml: `Typefamilyremoval.type_family_hint_id`. -/
def type_family_hint_id : String := "type_family"

/-- OCaml: `Undep.wf_func_id`. -/
def wf_func_id : String := "wf-lemma-func"

/-- OCaml: `Undep.wf_rel_id`. -/
def wf_rel_id : String := "wf-lemma-rel"

/-- OCaml: `Deftorel.axiom_hint_id`. The Lean backend renders a `DecD` carrying this hint as an
`opaque` (`get_top_level_construct_type`). -/
def axiom_hint_id : String := "axiom"

/-- OCaml: `Backend_interpreter.Interpreter.builtin_hint_id`. The Lean backend
renders a `DecD` carrying this hint as an `opaque` (`get_top_level_construct_type`). -/
def builtin_hint_id : String := "builtin"

end SpecTec.Middlend.Hintids
