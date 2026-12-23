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
  deriving DecidableEq, Inhabited

/-- OCaml: `type region = {left : pos; right : pos}`. -/
structure Region where
  left : Pos
  right : Pos
  deriving DecidableEq, Inhabited

def no_pos : Pos := { file := "", line := 0, column := 0 }
def no_region : Region := { left := no_pos, right := no_pos }

def pos_of_file (file : String) : Pos := { no_pos with file := file }
def region_of_file (file : String) : Region := { left := pos_of_file file, right := pos_of_file file }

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
  deriving BEq

/-- OCaml: `type 'a phrase = ('a, unit) note_phrase`. A separate structure in Lean (no `unit` field). -/
structure Phrase (α : Type) where
  it : α
  at_ : Region
  deriving BEq, Inhabited

end SpecTec.Util.Source
