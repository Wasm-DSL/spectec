/-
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
import SpecTec.Util.Error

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
