/-
Port of `spectec/src/util/source.ml` / `source.mli`.

Positions, regions and phrases (AST nodes annotated with a source region and, optionally, a note).

Deviations from the OCaml (all forced by Lean):
* the field `at` is called `at_` (`at` is a Lean keyword);
* equality: `Pos` / `Region` derive `DecidableEq` only, so their `==` is the lawful `instBEqOfDecidableEq`; the
  parametric `Phrase` / `NotePhrase` derive `BEq` together with `ReflBEq` / `LawfulBEq` (so that phrases of AST types
  that only have a `BEq` can be compared, and `==` is still provably reflexive / lawful when the payload's is);
* recursive AST types cannot nest through the generic `Phrase` structure without making every recursive function
  painful, so mutually recursive ASTs (EL, IL, AL) declare their phrase-wrapped types as single-constructor inductives
  `T.mk (it) (at_) [note]` inside the mutual block and get accessors `.it`, `.at_`, `.note` there. The generic
  `Phrase` / `NotePhrase` below are used for the non-recursive phrases (identifiers, atoms, ...).
-/
namespace SpecTec.Util.Source

/-! ## Positions and regions -/

/-- OCaml: `type pos = {file : string; line : int; column : int}`.
`line = -1` marks a binary offset (printed as hex), hence `Int`. -/
structure Pos where
  file : String
  line : Int
  column : Int
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited

/-- OCaml: `type region = {left : pos; right : pos}`. -/
structure Region where
  left : Pos
  right : Pos
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited

def no_pos : Pos := { file := "", line := 0, column := 0 }
def no_region : Region := { left := no_pos, right := no_pos }

def pos_of_file (file : String) : Pos := { no_pos with file := file }
def region_of_file (file : String) : Region := { left := pos_of_file file, right := pos_of_file file }

def before_region (r : Region) : Region := { left := r.left, right := r.left }
def after_region (r : Region) : Region := { left := r.right, right := r.right }

/-- OCaml's polymorphic `compare` on `pos` records: lexicographic on (file, line, column). -/
def Pos.le (p q : Pos) : Bool := compare p q != .gt
def Pos.min (p q : Pos) : Pos := if p.le q then p else q
def Pos.max (p q : Pos) : Pos := if q.le p then p else q

/-- OCaml's polymorphic `compare` on `pos = {file : string; line : int; column : int}` (fields in declaration order). -/
def ocaml_compare_pos (p q : Pos) : Ordering :=
  (compare p.file q.file).then ((compare p.line q.line).then (compare p.column q.column))

/-- OCaml's polymorphic `compare` on `region = {left : pos; right : pos}`. -/
def ocaml_compare_region (r s : Region) : Ordering :=
  (ocaml_compare_pos r.left s.left).then (ocaml_compare_pos r.right s.right)

/-- OCaml: `over_region`; raises `Invalid_argument "Source.over"` on `[]`. Here `[]` yields `no_region`
(callers never pass `[]` on successful runs). -/
def over_region : List Region → Region
  | [] => no_region
  | r :: rs => rs.foldl (fun r1 r2 => { left := r1.left.min r2.left, right := r1.right.max r2.right }) r

/-- `over_region` with OCaml's failure made visible: `none` where OCaml raises `Invalid_argument "Source.over"`.
Monadic callers: match on it and throw `Exn.invalid_argument "Source.over"`. -/
def over_region? : List Region → Option Region
  | [] => none
  | rs => some (over_region rs)

theorem over_region?_eq_some {rs : List Region} (h : rs ≠ []) : over_region? rs = some (over_region rs) := by
  cases rs with
  | nil => exact absurd rfl h
  | cons r rs => rfl

/-- Lower-case hexadecimal without prefix, as OCaml's `%x`: a negative `int` prints as its 63-bit two's complement. -/
def hex (n : Int) : String := String.ofList (Nat.toDigits 16 (if n < 0 then (n + 2 ^ 63).toNat else n.toNat))

def string_of_pos (pos : Pos) : String :=
  if pos.line = -1 then
    "0x" ++ hex pos.column
  else
    toString pos.line ++ "." ++ toString (pos.column + 1)

def string_of_range (left right : Pos) : String :=
  string_of_pos left ++ (if left == right then "" else "-" ++ string_of_pos right)

def string_of_region (r : Region) : String :=
  if r == region_of_file r.left.file then
    r.left.file
  else
    r.left.file ++ ":" ++ string_of_range r.left r.right

/-! ## Phrases -/

/-- OCaml: `type ('a, 'b) note_phrase = {at : region; it : 'a; note : 'b}`. -/
structure NotePhrase (α : Type) (β : Type) where
  it : α
  at_ : Region
  note : β
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Hashable, Inhabited

/-- OCaml: `type 'a phrase = ('a, unit) note_phrase`. A separate structure in Lean (no `unit` field). -/
structure Phrase (α : Type) where
  it : α
  at_ : Region
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Hashable, Inhabited

/-- OCaml: `it $ at`. -/
@[inline] def Phrase.of (it : α) (at_ : Region) : Phrase α := { it, at_ }
/-- OCaml: `it $$ (at % note)`. -/
@[inline] def NotePhrase.of (it : α) (at_ : Region) (note : β) : NotePhrase α β := { it, at_, note }

/-- OCaml: `Source.map`. -/
def Phrase.map (f : α → β) (p : Phrase α) : Phrase β := { it := f p.it, at_ := p.at_ }
def NotePhrase.map (f : α → β) (p : NotePhrase α γ) : NotePhrase β γ := { it := f p.it, at_ := p.at_, note := p.note }

/-! ## Sanity lemmas (checked specification of this module) -/

theorem before_region_idem (r : Region) : before_region (before_region r) = before_region r := rfl
theorem after_region_idem (r : Region) : after_region (after_region r) = after_region r := rfl
theorem over_region_singleton (r : Region) : over_region [r] = r := rfl
theorem Phrase.map_id (p : Phrase α) : p.map id = p := rfl
theorem Phrase.map_comp (f : α → β) (g : β → γ) (p : Phrase α) : (p.map f).map g = p.map (g ∘ f) := rfl
theorem string_of_region_file (f : String) : string_of_region (region_of_file f) = f := by
  simp [string_of_region, region_of_file, pos_of_file]

example : string_of_region ⟨⟨"a.spectec", 3, 0⟩, ⟨"a.spectec", 3, 4⟩⟩ = "a.spectec:3.1-3.5" := by decide
example : string_of_pos ⟨"m.wasm", -1, 255⟩ = "0xff" := by decide

end SpecTec.Util.Source
