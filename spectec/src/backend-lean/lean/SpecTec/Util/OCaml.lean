/-
OCaml standard-library compatibility helpers (no single OCaml counterpart: `Stdlib.String`, `Stdlib.List`, `Printf`,
`Filename`, native `int`, `int_of_string_opt`).

Conventions
* Lean 4.36 string API: `String.take`/`drop`/`trim…` return `String.Slice`, `String.Pos` is dependent, `String.mk` is
  deprecated. To stay robust, do string surgery through `s.toList : List Char` / `String.ofList`, or through the helpers
  below. Indices below are CODE-POINT indices; they coincide with OCaml's byte indices on ASCII strings (identifiers,
  file names and all generated names are ASCII). Only `escaped` works on the UTF-8 bytes, as OCaml does.
* OCaml functions that raise get a monadic version that throws the same exception (`Exn.failure "hd"`,
  `Exn.invalid_argument "List.map2"`, `Exn.not_found`, …) so that behaviour on bad input is preserved.
* Total OCaml list functions have direct Lean equivalents; use those: `List.rev`→`reverse`, `List.exists`→`any`,
  `List.for_all`→`all`, `List.mem`→`contains` (with the right `BEq`!), `List.concat_map`→`flatMap`,
  `List.filter_map`→`filterMap`, `List.find_opt`→`find?`, `List.assoc_opt`→`lookup`, `List.flatten`/`concat`→`flatten`,
  `List.split`→`unzip`, `List.mapi`→`mapIdx` (argument order differs), `List.fold_left f a l`→`l.foldl f a`,
  `List.fold_right f l a`→`l.foldr f a`, `List.partition`→`partition`, `List.init n f`→`List.ofFn`/`(List.range n).map f`.
-/
import SpecTec.Util.Error
import SpecTec.Util.Monad

namespace SpecTec.Util.OCaml
open SpecTec.Util.Error
open SpecTec.Util.Monad (PartialS)

/-! ## `Stdlib.String` -/
namespace Str

/-- `String.sub s pos len` (code-point indices; OCaml raises `Invalid_argument` when out of range, here it truncates:
use `sub?` when the OCaml exception is reachable). -/
def sub (s : String) (pos len : Nat) : String := String.ofList ((s.toList.drop pos).take len)

def sub? (s : String) (pos len : Nat) : Option String :=
  if pos + len ≤ s.length then some (sub s pos len) else none

/-- `String.index_opt s c`. -/
def index_opt (s : String) (c : Char) : Option Nat := s.toList.findIdx? (· == c)

/-- `String.rindex_opt s c`. -/
def rindex_opt (s : String) (c : Char) : Option Nat :=
  let cs := s.toList
  match cs.reverse.findIdx? (· == c) with
  | none => none
  | some j => some (cs.length - 1 - j)

/-- `String.contains s c`. -/
def contains (s : String) (c : Char) : Bool := s.toList.contains c

/-- `String.starts_with ~prefix s`. -/
def starts_with («prefix» s : String) : Bool := «prefix».toList.isPrefixOf s.toList

/-- `String.ends_with ~suffix s`. -/
def ends_with (suffix s : String) : Bool := suffix.toList.isSuffixOf s.toList

/-- `String.concat sep ss`. -/
def concat (sep : String) (ss : List String) : String := sep.intercalate ss

/-- `String.make n c`. -/
def make (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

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

def map_first (f : Char → Char) (s : String) : String :=
  match s.toList with
  | [] => s
  | c :: cs => String.ofList (f c :: cs)

/-- ASCII-only case maps, as OCaml's `Char.uppercase_ascii`/`lowercase_ascii`. -/
def upper_ascii_char (c : Char) : Char := if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c
def lower_ascii_char (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
def uppercase_ascii (s : String) : String := String.ofList (s.toList.map upper_ascii_char)
def lowercase_ascii (s : String) : String := String.ofList (s.toList.map lower_ascii_char)
def capitalize_ascii (s : String) : String := map_first upper_ascii_char s
def uncapitalize_ascii (s : String) : String := map_first lower_ascii_char s

/-- Length in the unit of the indices of this namespace (code points). Use it for index arithmetic that feeds
`sub`/`index_opt`/`rindex_opt` (`String.sub s 0 (String.length s - 1)` is `sub s 0 (length s - 1)`); use
`s.utf8ByteSize` when OCaml's byte count itself is observable. -/
def length (s : String) : Nat := s.length

/-- `s.[i]` (code-point index); `none` where OCaml raises `Invalid_argument "index out of bounds"`. -/
def get? (s : String) (i : Nat) : Option Char := s.toList[i]?

end Str

/-! ## `Printf` fragments -/

/-- Left-pad with `c` up to `width` characters (`%5d`, `%02X`, …). For `%5s` on a non-ASCII string OCaml counts
BYTES: use `width - s.utf8ByteSize` there. -/
def pad_left (c : Char) (width : Nat) (s : String) : String :=
  String.ofList (List.replicate (width - s.length) c) ++ s

/-- `Printf.sprintf "%x"` on a non-negative number. -/
def hex_lower (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `Printf.sprintf "%X"` on a non-negative number. -/
def hex_upper (n : Nat) : String := String.ofList ((Nat.toDigits 16 n).map Str.upper_ascii_char)

/-- `Printf.sprintf "%0<width>X"`. -/
def hex_upper_pad (width n : Nat) : String := pad_left '0' width (hex_upper n)

/-- `string_of_int`. -/
def string_of_int (i : Int) : String := toString i

/-! ## `Stdlib.List`, partial functions (monadic, throwing the OCaml exception) -/
namespace Lst
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α β γ : Type}

def hd : List α → m α
  | [] => throw (Exn.failure "hd")
  | x :: _ => pure x

def tl : List α → m (List α)
  | [] => throw (Exn.failure "tl")
  | _ :: xs => pure xs

/-- `List.nth l n` for `n ≥ 0` (`Failure "nth"` when too short). -/
def nth : List α → Nat → m α
  | [], _ => throw (Exn.failure "nth")
  | x :: _, 0 => pure x
  | _ :: xs, n + 1 => nth xs n

/-- `List.find p l` (`Not_found`). -/
def find (p : α → Bool) (l : List α) : m α :=
  match l.find? p with
  | some x => pure x
  | none => throw Exn.not_found

/-- `List.assoc a l` (`Not_found`); uses the `BEq` instance, so pick the one that matches OCaml's `=` at that type. -/
def assoc [BEq α] (a : α) (l : List (α × β)) : m β :=
  match l.lookup a with
  | some b => pure b
  | none => throw Exn.not_found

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

/-- `List.iter2`. -/
def iter2M (f : α → β → m Unit) : List α → List β → m Unit
  | [], [] => pure ()
  | a :: as, b :: bs => do f a b; iter2M f as bs
  | _, _ => throw (Exn.invalid_argument "List.iter2")

/-- `List.for_all2` (stops at the first `false`, like OCaml's `&&`). -/
def for_all2M (p : α → β → m Bool) : List α → List β → m Bool
  | [], [] => pure true
  | a :: as, b :: bs => do if (← p a b) then for_all2M p as bs else pure false
  | _, _ => throw (Exn.invalid_argument "List.for_all2")

def for_all2 (p : α → β → Bool) (l1 : List α) (l2 : List β) : m Bool := for_all2M (fun a b => pure (p a b)) l1 l2

/-- `List.exists2`. -/
def exists2M (p : α → β → m Bool) : List α → List β → m Bool
  | [], [] => pure false
  | a :: as, b :: bs => do if (← p a b) then pure true else exists2M p as bs
  | _, _ => throw (Exn.invalid_argument "List.exists2")

/-- `List.fold_left2`. -/
def fold_left2M (f : γ → α → β → m γ) : γ → List α → List β → m γ
  | acc, [], [] => pure acc
  | acc, a :: as, b :: bs => do let acc' ← f acc a b; fold_left2M f acc' as bs
  | _, _, _ => throw (Exn.invalid_argument "List.fold_left2")

/-- `List.fold_right2 f l1 l2 acc`: `f` runs from the LAST pair to the first; a length mismatch raises
`Invalid_argument "List.fold_right2"` BEFORE any call of `f` (the recursion reaches the end of the lists first). -/
def fold_right2M (f : α → β → γ → m γ) : List α → List β → γ → m γ
  | [], [], acc => pure acc
  | a :: as, b :: bs, acc => do let r ← fold_right2M f as bs acc; f a b r
  | _, _, _ => throw (Exn.invalid_argument "List.fold_right2")

/-- `List.nth l n` for an `int` index: `Invalid_argument "List.nth"` when `n < 0` (checked first, even on `[]`),
`Failure "nth"` when the list is too short. -/
def nth_int (l : List α) (n : Int) : m α :=
  if n < 0 then throw (Exn.invalid_argument "List.nth") else nth l n.toNat

/-- `Option.get` (`Invalid_argument "option is None"`). -/
def option_get : Option α → m α
  | some a => pure a
  | none => throw (Exn.invalid_argument "option is None")

end Lst

/-- `List.sort cmp l` = `List.stable_sort cmp l` (a stable merge sort). Same result as OCaml for every `cmp` that is
a total preorder (also for constant comparators). NOT the same for a non-transitive `cmp`, and the
comparator is called on different pairs in a different order: a `cmp` that raises or has effects must not go
through this function. -/
def sort {α : Type} (cmp : α → α → Ordering) (l : List α) : List α :=
  l.mergeSort (fun a b => cmp a b != .gt)

/-- `List.fold_left_map f acc l`. -/
def fold_left_map {α β γ : Type} (f : γ → α → γ × β) (acc : γ) (l : List α) : γ × List β :=
  let (acc', rs) := l.foldl (fun (acc, rs) x => let (acc', r) := f acc x; (acc', r :: rs)) (acc, [])
  (acc', rs.reverse)

/-! ## `partial_fixpoint` monotonicity of the `Lst.*M` combinators (in `PartialS σ`; no OCaml counterpart)

`partial_fixpoint` needs a monotonicity lemma for every combinator that encloses a recursive call;
core has them for `List.mapM` & co., these cover the `Lst` ones. -/

section Monotone
open Lean.Order

@[partial_fixpoint_monotone]
theorem monotone_iter2M {γ : Sort w} [PartialOrder γ] {σ α β : Type}
    (f : γ → α → β → PartialS σ Unit) (xs : List α) (ys : List β) (hf : monotone f) :
    monotone (fun x => Lst.iter2M (f x) xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [Lst.iter2M] <;> exact monotone_const _
  | cons a as ih =>
    cases ys with
    | nil => simp only [Lst.iter2M]; exact monotone_const _
    | cons b bs =>
      simp only [Lst.iter2M]
      apply monotone_bind
      · exact monotone_apply b _ (monotone_apply a _ hf)
      · apply monotone_of_monotone_apply; intro _
        exact ih _

@[partial_fixpoint_monotone]
theorem monotone_for_all2M {γ : Sort w} [PartialOrder γ] {σ α β : Type}
    (f : γ → α → β → PartialS σ Bool) (xs : List α) (ys : List β) (hf : monotone f) :
    monotone (fun x => Lst.for_all2M (f x) xs ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp only [Lst.for_all2M] <;> exact monotone_const _
  | cons a as ih =>
    cases ys with
    | nil => simp only [Lst.for_all2M]; exact monotone_const _
    | cons b bs =>
      simp only [Lst.for_all2M]
      apply monotone_bind
      · exact monotone_apply b _ (monotone_apply a _ hf)
      · apply monotone_of_monotone_apply; intro r
        cases r
        · exact monotone_const _
        · exact ih _

@[partial_fixpoint_monotone]
theorem monotone_map2M {γ : Sort w} [PartialOrder γ] {σ α β δ : Type}
    (f : γ → α → β → PartialS σ δ) (xs : List α) (ys : List β) (hf : monotone f) :
    monotone (fun x => Lst.map2M (f x) xs ys) := by
  induction xs, ys using Lst.map2M.induct with
  | case1 => simp only [Lst.map2M]; exact monotone_const _
  | case2 a b =>
    simp only [Lst.map2M]
    apply monotone_bind
    · exact monotone_apply b _ (monotone_apply a _ hf)
    · exact monotone_const _
  | case3 a1 a2 l1 b1 b2 l2 ih =>
    simp only [Lst.map2M]
    apply monotone_bind
    · exact monotone_apply b1 _ (monotone_apply a1 _ hf)
    · apply monotone_of_monotone_apply; intro r1
      apply monotone_bind
      · exact monotone_apply b2 _ (monotone_apply a2 _ hf)
      · apply monotone_of_monotone_apply; intro r2
        apply monotone_bind
        · exact ih
        · exact monotone_const _
  | case4 l1 l2 h1 h2 h3 =>
    match l1, l2 with
    | [], [] => exact absurd rfl (h1 rfl)
    | [a], [b] => exact absurd rfl (h2 a b rfl)
    | a1 :: a2 :: l1, b1 :: b2 :: l2 => exact absurd rfl (h3 a1 a2 l1 b1 b2 l2 rfl)
    | [], _ :: _ | _ :: _, [] | [_], _ :: _ :: _ | _ :: _ :: _, [_] =>
      simp only [Lst.map2M]; exact monotone_const _

@[partial_fixpoint_monotone]
theorem monotone_fold_left2M {γ : Sort w} [PartialOrder γ] {σ α β δ : Type}
    (f : γ → δ → α → β → PartialS σ δ) (acc : δ) (xs : List α) (ys : List β) (hf : monotone f) :
    monotone (fun x => Lst.fold_left2M (f x) acc xs ys) := by
  induction xs generalizing acc ys with
  | nil => cases ys <;> simp only [Lst.fold_left2M] <;> exact monotone_const _
  | cons a as ih =>
    cases ys with
    | nil => simp only [Lst.fold_left2M]; exact monotone_const _
    | cons b bs =>
      simp only [Lst.fold_left2M]
      apply monotone_bind
      · exact monotone_apply b _ (monotone_apply a _ (monotone_apply acc _ hf))
      · apply monotone_of_monotone_apply; intro acc'; exact ih _ _

end Monotone

/-! ## Monadic `List` helpers (no OCaml counterpart: `List.filter_map` / `List.partition` with an effectful argument) -/
namespace Lst
variable {m : Type → Type} [Monad m] {α β : Type}

/-- `List.filter_map f l` for an effectful `f`, applied in list order. -/
def filter_mapM (f : α → m (Option β)) : List α → m (List β)
  | [] => pure []
  | x :: l => do
    match ← f x with
    | none => filter_mapM f l
    | some v => do let r ← filter_mapM f l; pure (v :: r)

/-- `List.partition p l` for an effectful `p`, applied in list order. -/
def partitionM (p : α → m Bool) : List α → m (List α × List α)
  | [] => pure ([], [])
  | x :: l => do
    let b ← p x
    let (yes, no) ← partitionM p l
    pure (if b then (x :: yes, no) else (yes, x :: no))

end Lst

/-! ## OCaml's native `int` -/

/-- Wrap-around of OCaml's native 63-bit `int`: the representative of `i` modulo 2^63 in `[-2^62, 2^62)`. -/
def int_wrap (i : Int) : Int := (i + 4611686018427387904) % 9223372036854775808 - 4611686018427387904
/-- OCaml: `( + )` on `int`. -/
def int_add (a b : Int) : Int := int_wrap (a + b)
/-- OCaml: `( * )` on `int`. -/
def int_mul (a b : Int) : Int := int_wrap (a * b)

/-- No wrap-around inside the range of OCaml's `int`. -/
theorem int_wrap_of_range {i : Int} (h1 : -4611686018427387904 ≤ i) (h2 : i < 4611686018427387904) :
    int_wrap i = i := by
  unfold int_wrap; omega

/-- The result of `int_wrap` is an OCaml `int`. -/
theorem int_wrap_range (i : Int) : -4611686018427387904 ≤ int_wrap i ∧ int_wrap i < 4611686018427387904 := by
  unfold int_wrap; omega

theorem int_wrap_idem (i : Int) : int_wrap (int_wrap i) = int_wrap i :=
  int_wrap_of_range (int_wrap_range i).1 (int_wrap_range i).2

/-! ## `int_of_string_opt` (OCaml runtime `parse_intnat`, 63-bit) -/

/-- OCaml runtime `parse_digit`: `0-9`, `A-F`, `a-f`. (no OCaml counterpart) -/
def parse_digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- The digit loop of `parse_intnat` after the first digit: `_` is skipped, any other non-digit (or a digit `≥ base`)
ends the number, which is then rejected because the string is not fully consumed. The overflow tests of the C code
(`res > threshold`, `res < d`) are, together, `res ≥ 2^64`; the value is monotone so it is tested at the end.
(no OCaml counterpart) -/
def parse_digits (base : Nat) (res : Nat) : List Char → Option Nat
  | [] => some res
  | c :: cs =>
    if c == '_' then parse_digits base res cs
    else match parse_digit c with
      | some d => if d < base then parse_digits base (res * base + d) cs else none
      | none => none

/-- OCaml: `int_of_string_opt` (Stdlib; `caml_int_of_string` = `parse_intnat s 63`). (`Driver/Arg.lean` has a second,
independent transcription of the C code, `Driver.Arg.int_of_string_opt`.) -/
def int_of_string_opt (s : String) : Option Int :=
  let cs := s.toList
  let (sign, cs) : Int × List Char :=
    match cs with
    | '-' :: r => (-1, r)
    | '+' :: r => (1, r)
    | _ => (1, cs)
  let (base, signed, cs) : Nat × Bool × List Char :=
    match cs with
    | '0' :: c :: r =>
      if c == 'x' || c == 'X' then (16, false, r)
      else if c == 'o' || c == 'O' then (8, false, r)
      else if c == 'b' || c == 'B' then (2, false, r)
      else if c == 'u' || c == 'U' then (10, false, r)
      else (10, true, cs)
    | _ => (10, true, cs)
  match cs with
  | [] => none
  | c :: rest =>
    match parse_digit c with
    | none => none
    | some d =>
      if d < base then
        match parse_digits base d rest with
        | none => none
        | some res =>
          if res ≥ 2 ^ 64 then none
          else if signed then
            (if sign < 0 then (if res ≤ 2 ^ 62 then some (-(res : Int)) else none)
             else (if res < 2 ^ 62 then some (res : Int) else none))
          else
            (if res < 2 ^ 63 then some (int_wrap (sign * (res : Int))) else none)
      else none

/-! ## `Filename` (OCaml stdlib; used by the driver for `--rocq -o`: exe-spectec/main.ml, `Rocq` arm)

Ported from the OCaml 5.5 stdlib `filename.ml` (Unix `Sysdeps`: the only directory
separator is `/`). They work on characters; the only characters inspected are the ASCII `/` and `.`, so character and
byte positions give the same cuts. -/

namespace Filename

/-- `generic_basename is_dir_sep "." name` (filename.ml:36-48) on the reversed character list: drop the trailing
separators, then keep up to the previous separator; a name made only of separators gives its first character. -/
def basename (name : String) : String :=
  if name == "" then "."
  else
    let rev := name.toList.reverse
    let rest := rev.dropWhile (· == '/')
    match rest with
    | [] => String.ofList (name.toList.take 1)
    | _ => String.ofList (rest.takeWhile (· != '/')).reverse

/-- The local `check i0 i` of `extension_len`, on the characters before the dot (nearest first): the dot counts
only if a character other than `.` and `/` precedes its run of dots. `len` = length from the dot to the end. -/
def extension_len_check : List Char → Nat → Nat
  | [], _ => 0
  | c :: before, len =>
    if c == '/' then 0
    else if c == '.' then extension_len_check before len
    else len

/-- The local `search_dot i` of `extension_len`, on the characters from the end (`k` = characters already passed):
the last `.` of the last path component. -/
def extension_len_search_dot : List Char → Nat → Nat
  | [], _ => 0
  | c :: before, k =>
    if c == '/' then 0
    else if c == '.' then extension_len_check before (k + 1)
    else extension_len_search_dot before (k + 1)

/-- `extension_len name` (filename.ml:292-303): the length of the extension (`.` + suffix) of the last path
component; `0` if there is none, or if the last dot run starts the component. -/
def extension_len (name : String) : Nat :=
  extension_len_search_dot name.toList.reverse 0

/-- `Filename.remove_extension name` (filename.ml:314-316). -/
def remove_extension (name : String) : String :=
  let l := extension_len name
  if l == 0 then name else String.ofList (name.toList.take (name.toList.length - l))

end Filename

/-! ## Sanity checks -/

example : Str.escaped "a\"b\\c\n\t" = "a\\\"b\\\\c\\n\\t" := by native_decide
example : Str.escaped "é" = "\\195\\169" := by native_decide
example : Str.escaped "\x01'" = "\\001'" := by native_decide
example : Str.split_on_char ',' "a,b,,c" = ["a", "b", "", "c"] := by native_decide
example : Str.split_on_char ',' "" = [""] := by native_decide
example : Str.rindex_opt "a#b#12" '#' = some 3 := by native_decide
example : Str.sub "hello" 1 3 = "ell" := by native_decide
example : hex_upper_pad 2 10 = "0A" := by native_decide
example : hex_upper 255 = "FF" := by native_decide
example : sort compare [3, 1, 2] = [1, 2, 3] := by native_decide
example : fold_left_map (fun acc x => (acc + x, acc)) 0 [1, 2, 3] = (6, [0, 1, 3]) := by native_decide
example : (Lst.map2 (· + ·) [1, 2] [3] : Result (List Nat)) = .error (.invalid_argument "List.map2") := rfl
example : (Lst.hd ([] : List Nat) : Result Nat) = .error (.failure "hd") := rfl
example : Filename.remove_extension "wasm.v" = "wasm" := by native_decide
example : Filename.remove_extension "a/b.c/d" = "a/b.c/d" := by native_decide
example : Filename.remove_extension ".v" = ".v" := by native_decide
example : Filename.remove_extension "x/..v" = "x/..v" := by native_decide
example : Filename.remove_extension "x.tar.gz" = "x.tar" := by native_decide
example : Filename.basename "a/b/wasm.v" = "wasm.v" := by native_decide
example : Filename.basename "a/b/" = "b" := by native_decide
example : Filename.basename "///" = "/" := by native_decide

end SpecTec.Util.OCaml
