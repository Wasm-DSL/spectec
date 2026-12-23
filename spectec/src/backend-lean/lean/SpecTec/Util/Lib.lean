/-
Port of `spectec/src/util/lib.ml` / `lib.mli` ("Things that should be in the OCaml library...").

Every top-level definition of lib.ml has a Lean counterpart with the same name (the Lean backend uses only a few of
them). Sanity lemmas at the end.

Layout. The OCaml sub-modules become nested namespaces: `Lib.List.take` is `SpecTec.Util.Lib.List.take`,
`Lib.String.replace` is `SpecTec.Util.Lib.String.replace`, `Lib.Char.is_digit_ascii` is
`SpecTec.Util.Lib.Char.is_digit_ascii`, and the type `Lib.NonEmptyList.t` is `SpecTec.Util.Lib.NonEmptyList.T`.
The `include List` / `include String` of lib.ml are not reproduced: lib.mli hides them, so OCaml callers always reach
the Stdlib functions as `List.xxx` / `String.xxx` (in Lean: core `List` / `String`, or `Util/OCaml.lean`).
Do NOT `open SpecTec.Util.Lib` in client code: `List.take` would then be ambiguous with core's; write `Lib.List.take`.

Exceptions. The partial functions are generic in the monad (`[Monad m] [MonadExcept Exn m]`, as in `Util/OCaml.lean`)
and throw exactly the OCaml exception:
  `take`/`drop`/`split`/`split_hd`        `Failure "take"` / `"drop"` / `"split"` / `"split_hd"`
  `split_last`/`last`                     `Invalid_argument "option is None"` (from `Option.get`; lib.mli:14,16 wrongly
                                          says Failure: verified against the OCaml)
  `NonEmptyList.from_list_unsafe`         `Failure "NonEmptyList.from_list_unsafe: empty list"`
  `String.replace`                        `Failure "Str.replace: reference to unmatched group"` /
                                          `Failure "Str.replace: illegal backslash sequence"` (Str template errors)

OCaml `int` arguments are `Int` (so that a negative count fails exactly as in OCaml), except the index passed by
`fold_lefti`, which is always non-negative (`Nat`; its only caller feeds it to `String.make`).

Deviations (all forced by Lean's `Char` = Unicode scalar value, whereas an OCaml `char` is a byte):
* `Lib.Char.*` take a Lean `Char`: identical results on every byte value 0..255 read as `Char.ofNat b` (tested).
* `Lib.String.implode` / `explode` convert between `String` and `List Char` (code points); identical on ASCII. The only
  OCaml callers are in utf8.ml, which the Lean backend does not need.
* `Lib.String.replace` works on code points. It is byte-identical to the OCaml whenever the pattern is non-empty
  (UTF-8 is self-synchronising: a byte-level match of a valid UTF-8 pattern starts and ends on character boundaries)
  or the subject is ASCII. With an EMPTY pattern OCaml inserts the replacement between all BYTES (producing invalid
  UTF-8 for non-ASCII subjects, which a Lean `String` cannot hold); here it is inserted between code points. The two
  callers (improveids.ml:41, backend-prose/print.ml:492) use non-empty, backslash-free literals.
* `List.group_by` uses `List.hd g` on groups that are never empty; here the impossible `[]` case answers `false`
  instead of raising `Failure "hd"` (lemma `group_by_ne_nil` proves every group is non-empty).
-/
import SpecTec.Util.Error
import SpecTec.Util.Monad

namespace SpecTec.Util.Lib
open SpecTec.Util.Error

def fst3 {α β γ : Type} : α × β × γ → α
  | (x, _, _) => x

def snd3 {α β γ : Type} : α × β × γ → β
  | (_, y, _) => y

def thd3 {α β γ : Type} : α × β × γ → γ
  | (_, _, z) => z

/-! ## `module List` -/
namespace List
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α β : Type}

/-- OCaml: `take n xs` (raises `Failure "take"` if `n < 0` or `n > length xs`). -/
def take (n : Int) (xs : _root_.List α) : m (_root_.List α) :=
  match n, xs with
  | 0, _ => pure []
  | n, x :: xs' => if n > 0 then do let r ← take (n - 1) xs'; pure (x :: r) else failwith "take"
  | _, _ => failwith "take"

/-- OCaml: `drop n xs` (raises `Failure "drop"` if `n < 0` or `n > length xs`). -/
def drop (n : Int) (xs : _root_.List α) : m (_root_.List α) :=
  match n, xs with
  | 0, _ => pure xs
  | n, _ :: xs' => if n > 0 then drop (n - 1) xs' else failwith "drop"
  | _, _ => failwith "drop"

/-- OCaml: `split n xs` = `(take n xs, drop n xs)` in one pass (raises `Failure "split"`). -/
def split (n : Int) (xs : _root_.List α) : m (_root_.List α × _root_.List α) :=
  match n, xs with
  | 0, _ => pure ([], xs)
  | n, x :: xs' =>
    if n > 0 then do
      let (xs1', xs2') ← split (n - 1) xs'
      pure (x :: xs1', xs2')
    else failwith "split"
  | _, _ => failwith "split"

/-- OCaml: `split_hd` (raises `Failure "split_hd"` on `[]`). -/
def split_hd : _root_.List α → m (α × _root_.List α)
  | x :: xs => pure (x, xs)
  | _ => failwith "split_hd"

/-- OCaml: `split_last_opt'` (not exported by lib.mli; accumulator of the elements seen so far, reversed). -/
def split_last_opt' (ys : _root_.List α) : _root_.List α → Option (_root_.List α × α)
  | [x] => some (ys.reverse, x)
  | x :: xs => split_last_opt' (x :: ys) xs
  | [] => none

def split_last_opt (xs : _root_.List α) : Option (_root_.List α × α) := split_last_opt' [] xs

/-- OCaml: `split_last l = Option.get (split_last_opt l)` (raises `Invalid_argument "option is None"`). -/
def split_last (l : _root_.List α) : m (_root_.List α × α) :=
  match split_last_opt l with
  | some r => pure r
  | none => invalid_arg "option is None"

def last_opt (l : _root_.List α) : Option α := Option.map Prod.snd (split_last_opt l)

/-- OCaml: `last l = snd (split_last l)` (raises `Invalid_argument "option is None"`). -/
def last (l : _root_.List α) : m α := do
  let r ← split_last l
  pure r.2

/-- OCaml: `nub pred xs`: keeps the first occurrence; `pred x y` is called with `x` the EARLIER element.
(Recursion on a filtered tail: well-founded on the length.) -/
def nub (pred : α → α → Bool) : _root_.List α → _root_.List α
  | [] => []
  | x :: xs => x :: nub pred (xs.filter (fun y => !(pred x y)))
termination_by xs => xs.length
decreasing_by
  simp only [_root_.List.length_cons, _root_.List.length_unattach]
  exact Nat.lt_succ_of_le (Nat.le_trans (_root_.List.length_filter_le _ _) (by simp))

/-- `nub pred xs` for an effectful predicate in `PartialS σ` (no OCaml counterpart; same clause structure as `nub`:
`x :: nubM pred (filter (not (pred x)) xs)`; the filter runs in list order, before the recursive call). Tier 2: the
recursion is on a filtered list in a partial monad. -/
def nubM {σ : Type} (pred : α → α → SpecTec.Util.Monad.PartialS σ Bool) :
    _root_.List α → SpecTec.Util.Monad.PartialS σ (_root_.List α)
  | [] => pure []
  | x :: xs => do
    let xs' ← xs.filterM (fun y => do let b ← pred x y; pure (!b))
    let r ← nubM pred xs'
    pure (x :: r)
partial_fixpoint

def filter_not (pred : α → Bool) : _root_.List α → _root_.List α := _root_.List.filter (fun x => !(pred x))

def flatten_opt : _root_.List (Option α) → Option (_root_.List α)
  | [] => some []
  | none :: _ => none
  | some x :: xos =>
    match flatten_opt xos with
    | some xs => some (x :: xs)
    | none => none

/-- OCaml: `fold_lefti f init xs` (`f i acc x`, index from 0). -/
def fold_lefti (f : Nat → β → α → β) (init : β) (xs : _root_.List α) : β :=
  let rec aux (i : Nat) (acc : β) (xs : _root_.List α) : β :=
    match xs with
    | [] => acc
    | hd :: tl => aux (i + 1) (f i acc hd) tl
  aux 0 init xs

/-- OCaml: `group_by eq xs`. Quirk kept: the group that `hd` joins is MOVED TO THE END (`diff @ [group @ [hd]]`), and
if `hd` matches several groups (non-transitive `eq`) a new group is started. `eq hd g0` is called with `hd` the new
element and `g0` the first element of the group. -/
def group_by (eq : α → α → Bool) (xs : _root_.List α) : _root_.List (_root_.List α) :=
  let rec aux (acc : _root_.List (_root_.List α)) (xs : _root_.List α) : _root_.List (_root_.List α) :=
    match xs with
    | [] => acc
    | hd :: tl =>
      -- OCaml: `eq hd (List.hd g)`; groups are never empty (`group_by_aux_ne_nil`), so the `[]` case (OCaml:
      -- `Failure "hd"`) is unreachable.
      let (same, diff) := acc.partition (fun g => match g with | g0 :: _ => eq hd g0 | [] => false)
      match same with
      | [group] => aux (diff ++ [group ++ [hd]]) tl
      | _ => aux (acc ++ [[hd]]) tl
  aux [] xs

end List

/-! ## `module Char` (OCaml `char` = byte; here a Lean `Char`, see the header) -/
namespace Char

def is_digit_ascii (c : _root_.Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')
def is_uppercase_ascii (c : _root_.Char) : Bool := decide ('A' ≤ c) && decide (c ≤ 'Z')
def is_lowercase_ascii (c : _root_.Char) : Bool := decide ('a' ≤ c) && decide (c ≤ 'z')
def is_letter_ascii (c : _root_.Char) : Bool := is_uppercase_ascii c || is_lowercase_ascii c

end Char

/-! ## `module String` -/
namespace String
variable {m : Type → Type} [Monad m] [MonadExcept Exn m]

/-- OCaml: `implode cs` (bytes → string; here code points → string). -/
def implode (cs : _root_.List _root_.Char) : _root_.String := _root_.String.ofList cs

/-- OCaml: `explode s` (string → bytes; here string → code points). -/
def explode (s : _root_.String) : _root_.List _root_.Char := s.toList

/-- Str's replacement-template expansion (`re_replacement_text`, otherlibs/str/strstubs.c) for a match of a
`Str.regexp_string` pattern, whose only group is group 0 = the matched text `matched`: `\\` gives `\`, `\0` the matched
text, `\1`..`\9` raise `Failure "Str.replace: reference to unmatched group"`, a trailing `\` raises
`Failure "Str.replace: illegal backslash sequence"`, any other `\c` is kept as the two characters `\c`. The C code
validates the whole template before producing output; scanning left to right and stopping at the first problem
reports the same error. (no OCaml counterpart in lib.ml: part of `Str.global_replace`) -/
def replacement_text (repl matched : _root_.List _root_.Char) : m (_root_.List _root_.Char) :=
  match repl with
  | [] => pure []
  | ['\\'] => failwith "Str.replace: illegal backslash sequence"
  | '\\' :: c :: r =>
    if c == '\\' then do let t ← replacement_text r matched; pure ('\\' :: t)
    else if c == '0' then do let t ← replacement_text r matched; pure (matched ++ t)
    else if '1' ≤ c ∧ c ≤ '9' then failwith "Str.replace: reference to unmatched group"
    else do let t ← replacement_text r matched; pure ('\\' :: c :: t)
  | c :: r => do let t ← replacement_text r matched; pure (c :: t)

/-- `Str.global_replace (Str.regexp_string (p0 :: ps)) repl` on the remaining text: leftmost, non-overlapping matches;
the template is expanded at every match, before the rest of the text is searched (as `global_substitute` does).
(no OCaml counterpart in lib.ml) -/
def replace_nonempty (p0 : _root_.Char) (ps : _root_.List _root_.Char) (repl : _root_.List _root_.Char) :
    _root_.List _root_.Char → m (_root_.List _root_.Char)
  | [] => pure []
  | c :: cs =>
    if (p0 :: ps).isPrefixOf (c :: cs) then do
      let t ← replacement_text repl (p0 :: ps)
      let rest ← replace_nonempty p0 ps repl (cs.drop ps.length)
      pure (t ++ rest)
    else do
      let rest ← replace_nonempty p0 ps repl cs
      pure (c :: rest)
termination_by xs => xs.length
decreasing_by
  all_goals simp only [_root_.List.length_cons, _root_.List.length_drop]
  all_goals omega

/-- `Str.global_replace (Str.regexp_string "") repl`: the empty pattern matches before every character and at the
end; after an empty match the search restarts one position further. (no OCaml counterpart in lib.ml) -/
def replace_empty (repl : _root_.List _root_.Char) : _root_.List _root_.Char → m (_root_.List _root_.Char)
  | [] => replacement_text repl []
  | c :: cs => do
    let t ← replacement_text repl []
    let rest ← replace_empty repl cs
    pure (t ++ c :: rest)

/-- OCaml: `replace pattern replacement s = Str.global_replace (Str.regexp_string pattern) replacement s`: replaces
every (leftmost, non-overlapping) occurrence of the literal `pattern`; `replacement` is a Str TEMPLATE (see
`replacement_text`), expanded only if there is at least one match. -/
def replace (pattern replacement s : _root_.String) : m _root_.String := do
  let r ← match pattern.toList with
    | [] => replace_empty replacement.toList s.toList
    | p0 :: ps => replace_nonempty p0 ps replacement.toList s.toList
  pure (_root_.String.ofList r)

end String

/-! ## `module NonEmptyList` -/
namespace NonEmptyList
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α : Type}

/-- OCaml: `type 'a t = {head : 'a; tail : 'a list}` (no printer, neither in util nor in lean_ast.ml). Lean code may
build values directly as `⟨head, tail⟩` where OCaml calls `from_list_unsafe` on a literal non-empty list. -/
structure T (α : Type) where
  head : α
  tail : _root_.List α
  deriving BEq, DecidableEq, Repr, Inhabited

/-- OCaml: `from_list_unsafe` (raises `Failure "NonEmptyList.from_list_unsafe: empty list"` on `[]`). -/
def from_list_unsafe (l : _root_.List α) : m (T α) :=
  match l with
  | [] => failwith "NonEmptyList.from_list_unsafe: empty list"
  | head :: tail => pure { head, tail }

/-- OCaml: `from_list l` (= `Some (from_list_unsafe l)` on non-empty lists, lemma `from_list_eq`). -/
def from_list (l : _root_.List α) : Option (T α) :=
  match l with
  | [] => none
  | head :: tail => some { head, tail }

def to_list (nel : T α) : _root_.List α := nel.head :: nel.tail

end NonEmptyList

/-! ## Sanity lemmas (no OCaml counterpart) -/

namespace List
variable {α β : Type}

/-! ### `take` / `drop` / `split`: in range they agree with core's `List.take` / `List.drop` in every lawful monad;
out of range (`n < 0` or `n > length`) they raise the OCaml `Failure`. -/
section InRange
variable {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept Exn m]

theorem take_of_le (n : Nat) (xs : _root_.List α) (h : n ≤ xs.length) :
    (take (n : Int) xs : m _) = pure (xs.take n) := by
  induction xs generalizing n with
  | nil => simp at h; subst h; simp [take]
  | cons x xs ih =>
    cases n with
    | zero => simp [take]
    | succ k =>
      simp only [_root_.List.length_cons] at h
      rw [take.eq_2 _ _ _ (by omega), ite_eq_left (by omega)]
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this, ih k (by omega)]
      simp

omit [LawfulMonad m] in
theorem drop_of_le (n : Nat) (xs : _root_.List α) (h : n ≤ xs.length) :
    (drop (n : Int) xs : m _) = pure (xs.drop n) := by
  induction xs generalizing n with
  | nil => simp at h; subst h; simp [drop]
  | cons x xs ih =>
    cases n with
    | zero => simp [drop]
    | succ k =>
      simp only [_root_.List.length_cons] at h
      rw [drop.eq_2 _ _ _ (by omega), ite_eq_left (by omega)]
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this, ih k (by omega)]
      simp

theorem split_of_le (n : Nat) (xs : _root_.List α) (h : n ≤ xs.length) :
    (split (n : Int) xs : m _) = pure (xs.take n, xs.drop n) := by
  induction xs generalizing n with
  | nil => simp at h; subst h; simp [split]
  | cons x xs ih =>
    cases n with
    | zero => simp [split]
    | succ k =>
      simp only [_root_.List.length_cons] at h
      rw [split.eq_2 _ _ _ (by omega), ite_eq_left (by omega)]
      have : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by omega
      rw [this, ih k (by omega)]
      simp

/-- `split` = `(take, drop)` in range; together they rebuild the list. -/
theorem split_eq_take_drop (n : Nat) (xs : _root_.List α) (h : n ≤ xs.length) :
    (split (n : Int) xs : m _) = (do let a ← take (n : Int) xs; let b ← drop (n : Int) xs; pure (a, b)) := by
  rw [split_of_le n xs h, take_of_le n xs h, drop_of_le n xs h]; simp

theorem split_append (n : Nat) (xs : _root_.List α) (h : n ≤ xs.length) :
    ((fun p => p.1 ++ p.2) <$> (split (n : Int) xs : m _)) = pure xs := by
  rw [split_of_le n xs h]; simp

omit [LawfulMonad m] in
theorem split_hd_cons (x : α) (xs : _root_.List α) : (split_hd (x :: xs) : m _) = pure (x, xs) := rfl

end InRange

section OutOfRange

theorem take_fail (n : Int) (xs : _root_.List α) (h : n < 0 ∨ (xs.length : Int) < n) :
    (take n xs : Result _) = .error (.failure "take") := by
  induction xs generalizing n with
  | nil => rw [take.eq_3 _ _ (by omega) (by simp)]; rfl
  | cons x xs ih =>
    simp only [_root_.List.length_cons] at h
    rw [take.eq_2 _ _ _ (by omega)]
    by_cases hn : n > 0
    · rw [ite_eq_left hn, ih (n - 1) (by omega)]; rfl
    · rw [ite_eq_right hn]; rfl

theorem drop_fail (n : Int) (xs : _root_.List α) (h : n < 0 ∨ (xs.length : Int) < n) :
    (drop n xs : Result _) = .error (.failure "drop") := by
  induction xs generalizing n with
  | nil => rw [drop.eq_3 _ _ (by omega) (by simp)]; rfl
  | cons x xs ih =>
    simp only [_root_.List.length_cons] at h
    rw [drop.eq_2 _ _ _ (by omega)]
    by_cases hn : n > 0
    · rw [ite_eq_left hn, ih (n - 1) (by omega)]
    · rw [ite_eq_right hn]; rfl

theorem split_fail (n : Int) (xs : _root_.List α) (h : n < 0 ∨ (xs.length : Int) < n) :
    (split n xs : Result _) = .error (.failure "split") := by
  induction xs generalizing n with
  | nil => rw [split.eq_3 _ _ (by omega) (by simp)]; rfl
  | cons x xs ih =>
    simp only [_root_.List.length_cons] at h
    rw [split.eq_2 _ _ _ (by omega)]
    by_cases hn : n > 0
    · rw [ite_eq_left hn, ih (n - 1) (by omega)]; rfl
    · rw [ite_eq_right hn]; rfl

/-- `take` succeeds exactly in range (`Result` version of the two lemmas above). -/
theorem take_ok_iff (n : Int) (xs : _root_.List α) :
    (∃ r, (take n xs : Result _) = .ok r) ↔ (0 ≤ n ∧ n ≤ (xs.length : Int)) := by
  constructor
  · intro ⟨r, hr⟩
    refine Decidable.byContradiction fun hn => ?_
    rw [take_fail n xs (by omega)] at hr; cases hr
  · intro ⟨h0, h1⟩
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k := ⟨n.toNat, by omega⟩
    exact ⟨_, take_of_le k xs (by omega)⟩

theorem split_hd_nil : (split_hd ([] : _root_.List α) : Result _) = .error (.failure "split_hd") := rfl

end OutOfRange

/-! ### `split_last_opt` / `split_last` / `last` -/

theorem split_last_opt'_append (ys xs : _root_.List α) (l : α) :
    split_last_opt' ys (xs ++ [l]) = some (ys.reverse ++ xs, l) := by
  induction xs generalizing ys with
  | nil => simp [split_last_opt']
  | cons x xs ih =>
    rw [_root_.List.cons_append, split_last_opt'.eq_2 _ _ _ (by simp), ih]
    simp

theorem split_last_opt_nil : split_last_opt ([] : _root_.List α) = none := rfl

theorem split_last_opt_append (xs : _root_.List α) (l : α) : split_last_opt (xs ++ [l]) = some (xs, l) := by
  simp [split_last_opt, split_last_opt'_append]

theorem split_last_opt_eq_some_iff (xs i : _root_.List α) (l : α) :
    split_last_opt xs = some (i, l) ↔ xs = i ++ [l] := by
  rcases _root_.List.eq_nil_or_concat xs with h | ⟨xs', b, h⟩
  · subst h; simp [split_last_opt_nil]
  · subst h
    rw [_root_.List.concat_eq_append, split_last_opt_append]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      have := _root_.List.append_inj' h rfl
      exact ⟨this.1, by simpa using this.2⟩

theorem last_opt_append (xs : _root_.List α) (l : α) : last_opt (xs ++ [l]) = some l := by
  simp [last_opt, split_last_opt_append]

theorem split_last_append {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept Exn m]
    (xs : _root_.List α) (l : α) : (split_last (xs ++ [l]) : m _) = pure (xs, l) := by
  simp [split_last, split_last_opt_append]

theorem last_append {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept Exn m]
    (xs : _root_.List α) (l : α) : (last (xs ++ [l]) : m _) = pure l := by
  simp [last, split_last_append]

theorem split_last_nil : (split_last ([] : _root_.List α) : Result _) = .error (.invalid_argument "option is None") :=
  rfl

theorem last_nil : (last ([] : _root_.List α) : Result _) = .error (.invalid_argument "option is None") := rfl

/-! ### `nub` -/

theorem nub_cons (pred : α → α → Bool) (x : α) (xs : _root_.List α) :
    nub pred (x :: xs) = x :: nub pred (xs.filter (fun y => !(pred x y))) := by
  rw [nub]

/-- `nub` only deletes elements. -/
theorem nub_sublist (pred : α → α → Bool) : ∀ xs : _root_.List α, (nub pred xs).Sublist xs
  | [] => by simp [nub]
  | x :: xs => by
    rw [nub_cons]
    exact ((nub_sublist pred _).trans _root_.List.filter_sublist).cons_cons x
termination_by xs => xs.length
decreasing_by simp only [_root_.List.length_cons]; exact Nat.lt_succ_of_le (_root_.List.length_filter_le _ _)

/-- No element of the result is `pred`-related to a LATER one. -/
theorem nub_pairwise (pred : α → α → Bool) : ∀ xs : _root_.List α,
    (nub pred xs).Pairwise (fun a b => pred a b = false)
  | [] => by simp [nub]
  | x :: xs => by
    rw [nub_cons, _root_.List.pairwise_cons]
    refine ⟨fun y hy => ?_, nub_pairwise pred _⟩
    have := _root_.List.mem_filter.mp ((nub_sublist pred _).subset hy)
    simpa using this.2
termination_by xs => xs.length
decreasing_by simp only [_root_.List.length_cons]; exact Nat.lt_succ_of_le (_root_.List.length_filter_le _ _)

/-- A list without related pairs is a fixed point of `nub`. -/
theorem nub_of_pairwise (pred : α → α → Bool) : ∀ xs : _root_.List α,
    xs.Pairwise (fun a b => pred a b = false) → nub pred xs = xs
  | [] => by simp [nub]
  | x :: xs => by
    intro h
    rw [_root_.List.pairwise_cons] at h
    rw [nub_cons, _root_.List.filter_eq_self.mpr (fun y hy => by simp [h.1 y hy])]
    rw [nub_of_pairwise pred xs h.2]
termination_by xs => xs.length

theorem nub_idem (pred : α → α → Bool) (xs : _root_.List α) : nub pred (nub pred xs) = nub pred xs :=
  nub_of_pairwise pred _ (nub_pairwise pred xs)

theorem nubM_nil {σ : Type} (pred : α → α → SpecTec.Util.Monad.PartialS σ Bool) : nubM pred [] = pure [] := by
  rw [nubM]

theorem nubM_cons {σ : Type} (pred : α → α → SpecTec.Util.Monad.PartialS σ Bool) (x : α) (xs : _root_.List α) :
    nubM pred (x :: xs) = (do
      let xs' ← xs.filterM (fun y => do let b ← pred x y; pure (!b))
      let r ← nubM pred xs'
      pure (x :: r)) := by
  rw [nubM]

/-- With a lawful `==`, `nub (· == ·)` removes duplicates. -/
theorem nub_nodup [BEq α] [LawfulBEq α] (xs : _root_.List α) : (nub (· == ·) xs).Nodup := by
  have := nub_pairwise (fun a b : α => a == b) xs
  refine this.imp ?_
  intro a b h hab; subst hab; simp at h

/-! ### `filter_not`, `flatten_opt`, `fold_lefti` -/

theorem filter_not_eq (pred : α → Bool) (xs : _root_.List α) : filter_not pred xs = xs.filter (fun x => !pred x) := rfl

theorem map_some_inj (a b : _root_.List α) : a.map some = b.map some → a = b := by
  induction a generalizing b with
  | nil => intro h; cases b <;> simp_all
  | cons x a ih =>
    intro h
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [_root_.List.map_cons, _root_.List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih b h.2]

theorem flatten_opt_eq_some_iff (xs : _root_.List (Option α)) (ys : _root_.List α) :
    flatten_opt xs = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [flatten_opt]
  | cons xo xos ih =>
    cases xo with
    | none => cases ys <;> simp [flatten_opt]
    | some x =>
      simp only [flatten_opt]
      cases h : flatten_opt xos with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro heq
        cases ys with
        | nil => cases heq
        | cons y ys' =>
          simp only [_root_.List.map_cons, _root_.List.cons.injEq] at heq
          exact absurd ((ih ys').mpr heq.2) (by simp [h])
      | some zs =>
        have hx := (ih zs).mp h
        subst hx
        dsimp only
        constructor
        · intro e; simp only [Option.some.injEq] at e; subst e; rfl
        · intro e
          have := map_some_inj (x :: zs) ys (by simpa using e)
          subst this; rfl

theorem flatten_opt_map_some (ys : _root_.List α) : flatten_opt (ys.map some) = some ys :=
  (flatten_opt_eq_some_iff _ _).mpr rfl

theorem fold_lefti_aux_const (f : β → α → β) (i : Nat) (acc : β) (xs : _root_.List α) :
    fold_lefti.aux (fun _ => f) i acc xs = xs.foldl f acc := by
  induction xs generalizing i acc with
  | nil => rfl
  | cons x xs ih => exact ih _ _

/-- Ignoring the index, `fold_lefti` is `fold_left`. -/
theorem fold_lefti_const (f : β → α → β) (init : β) (xs : _root_.List α) :
    fold_lefti (fun _ => f) init xs = xs.foldl f init := fold_lefti_aux_const f 0 init xs

/-! ### `group_by`: groups are non-empty and together are a permutation of the input -/

theorem group_by_aux_cons (eq : α → α → Bool) (acc : _root_.List (_root_.List α)) (hd : α) (tl : _root_.List α) :
    group_by.aux eq acc (hd :: tl) =
      let p := fun (g : _root_.List α) => match g with | g0 :: _ => eq hd g0 | [] => false
      match acc.filter p with
      | [group] => group_by.aux eq (acc.filter (fun g => !p g) ++ [group ++ [hd]]) tl
      | _ => group_by.aux eq (acc ++ [[hd]]) tl := by
  rw [group_by.aux]
  simp only [_root_.List.partition_eq_filter_filter]
  rfl

theorem group_by_aux_ne_nil (eq : α → α → Bool) (acc : _root_.List (_root_.List α)) (xs : _root_.List α)
    (hacc : ∀ g ∈ acc, g ≠ []) : ∀ g ∈ group_by.aux eq acc xs, g ≠ [] := by
  induction xs generalizing acc with
  | nil => simpa [group_by.aux] using hacc
  | cons hd tl ih =>
    rw [group_by_aux_cons]
    dsimp only
    split
    · apply ih
      intro g hg
      simp only [_root_.List.mem_append, _root_.List.mem_singleton] at hg
      rcases hg with hg | hg
      · exact hacc g (_root_.List.mem_filter.mp hg).1
      · subst hg; simp
    · apply ih
      intro g hg
      simp only [_root_.List.mem_append, _root_.List.mem_singleton] at hg
      rcases hg with hg | hg
      · exact hacc g hg
      · subst hg; simp

theorem group_by_ne_nil (eq : α → α → Bool) (xs : _root_.List α) : ∀ g ∈ group_by eq xs, g ≠ [] :=
  group_by_aux_ne_nil eq [] xs (by simp)

private theorem flatten_filter_perm (p : _root_.List α → Bool) (acc : _root_.List (_root_.List α))
    (group : _root_.List α) (h : acc.filter p = [group]) :
    ((acc.filter (fun g => !p g)).flatten ++ group).Perm acc.flatten := by
  have h1 := (_root_.List.filter_append_perm p acc).flatten
  rw [h, _root_.List.flatten_append] at h1
  simp only [_root_.List.flatten_cons, _root_.List.flatten_nil, _root_.List.append_nil] at h1
  exact _root_.List.perm_append_comm.trans h1

theorem group_by_aux_perm (eq : α → α → Bool) (acc : _root_.List (_root_.List α)) (xs : _root_.List α) :
    (group_by.aux eq acc xs).flatten.Perm (acc.flatten ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [group_by.aux]
  | cons hd tl ih =>
    rw [group_by_aux_cons]
    dsimp only
    split
    · next group heq =>
      refine (ih _).trans ?_
      simp only [_root_.List.flatten_append, _root_.List.flatten_cons, _root_.List.flatten_nil,
        _root_.List.append_nil, _root_.List.append_assoc, _root_.List.singleton_append]
      rw [← _root_.List.append_assoc]
      exact (flatten_filter_perm _ acc group heq).append_right _
    · refine (ih _).trans ?_
      simp

/-- `group_by` loses and duplicates nothing: concatenating the groups gives a permutation of the input. -/
theorem group_by_perm (eq : α → α → Bool) (xs : _root_.List α) : (group_by eq xs).flatten.Perm xs := by
  have := group_by_aux_perm eq [] xs
  simp only [_root_.List.flatten_nil, _root_.List.nil_append] at this
  exact this

/-! ### `NonEmptyList` -/
end List

namespace NonEmptyList
variable {α : Type}

theorem to_list_ne_nil (nel : T α) : to_list nel ≠ [] := by simp [to_list]

theorem from_list_to_list (nel : T α) : from_list (to_list nel) = some nel := rfl

theorem to_list_of_from_list (l : _root_.List α) (nel : T α) (h : from_list l = some nel) : to_list nel = l := by
  cases l with
  | nil => cases h
  | cons x xs => cases h; rfl

/-- `from_list` is `from_list_unsafe` with the exception turned into `None` (OCaml: `| l -> Some (from_list_unsafe l)`). -/
theorem from_list_eq (l : _root_.List α) : from_list l = (from_list_unsafe l : Result _).toOption := by
  cases l <;> rfl

theorem from_list_unsafe_nil :
    (from_list_unsafe ([] : _root_.List α) : Result _) = .error (.failure "NonEmptyList.from_list_unsafe: empty list") :=
  rfl

end NonEmptyList

/-! ### `String.replace` -/
namespace String

/-- A template without backslashes is copied verbatim (the case of both OCaml callers). -/
theorem replacement_text_plain {m : Type → Type} [Monad m] [LawfulMonad m] [MonadExcept Exn m]
    (repl matched : _root_.List _root_.Char) (h : '\\' ∉ repl) :
    (replacement_text repl matched : m _) = pure repl := by
  induction repl with
  | nil => simp [replacement_text]
  | cons c r ih =>
    have hc : c ≠ '\\' := fun e => h (e ▸ _root_.List.mem_cons_self)
    have hr : '\\' ∉ r := fun e => h (_root_.List.mem_cons_of_mem _ e)
    rw [replacement_text.eq_4 _ _ _ (fun h' _ => hc h') (fun _ _ h' _ => hc h'), ih hr]
    simp

end String

end SpecTec.Util.Lib
