/-
The IL of SpecTec embedded in Lean, the input of the Lean backend: the datatypes of OCaml `Il.Ast`
(`spectec/src/il/ast.ml`) and what they are built from (positions, regions and phrases of `Util.Source`; atoms, mixfix
operators, boolean and numeric operators and numbers of `Xl`), their instances (among them the structural equality
`beq_*`, OCaml's polymorphic `=`) and the small functions on them that the backend uses. `Il/Json.lean` reads these
types from JSON, in a format that follows the declarations here. Each part keeps the namespace of the OCaml module it
ports (`SpecTec.Util.Source`, `SpecTec.Xl.Atom`, `SpecTec.Xl.Mixop`, `SpecTec.Xl.Bool`, `SpecTec.Xl.Num`,
`SpecTec.Il.Ast`).
-/

/-! # Positions, regions, phrases (OCaml `Util.Source`)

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

/-! # Atoms (OCaml `Xl.Atom`)

Port of `spectec/src/xl/atom.ml`.

OCaml: `type atom = (atom', info) note_phrase` where `info = {mutable def : string; mutable case : string}`.
The info record is MUTATED by the elaborator (frontend/elab.ml, two sites) after atoms have been created and shared
between EL and IL. In Lean `Info` is immutable: atoms carry their final info (the JSON writer reads them after elaboration).
-/

namespace SpecTec.Xl.Atom
open SpecTec.Util.Source

/-- OCaml: `type info = {mutable def : string; mutable case : string}` (`def`/`case` are Lean keywords). -/
structure Info where
  def_ : String
  case_ : String
  deriving DecidableEq

inductive Atom' where
  | Atom (id : String)
  | Infinity
  | Bot
  | Top
  | Dot
  | Dot2
  | Dot3
  | Semicolon
  | Slash
  | Backslash
  | Not
  | And
  | Or
  | Mem
  | NotMem
  | Arrow
  | Arrow2
  | ArrowSub
  | Arrow2Sub
  | Colon
  | ColonSub
  | Sub
  | Sup
  | Assign
  | Equal
  | EqualSub
  | NotEqual
  | Less
  | Greater
  | LessEqual
  | GreaterEqual
  | Equiv
  | EquivSub
  | Approx
  | ApproxSub
  | Sim
  | SimSub
  | SqArrow
  | SqArrowSub
  | SqArrowStar
  | SqArrowStarSub
  | Prec
  | Succ
  | PrecSub
  | SuccSub
  | Turnstile
  | TurnstileSub
  | Tilesturn
  | TilesturnSub
  | Quest
  | Star
  | Iter
  | Plus
  | Minus
  | PlusMinus
  | MinusPlus
  | Times
  | Comma
  | Cat
  | Bar
  | BigAnd
  | BigOr
  | BigForall
  | BigExists
  | BigAdd
  | BigMul
  | BigCat
  | LParen
  | RParen
  | LBrack
  | RBrack
  | LBrace
  | RBrace
  deriving DecidableEq

abbrev Atom := NotePhrase Atom' Info

/-- OCaml: `Atom.eq` (compares the atom proper, ignoring region and info). -/
def eq (atom1 atom2 : Atom) : Bool := atom1.it == atom2.it

/-- Index of a constructor among the constant constructors, in declaration order. -/
private def constIdx : Atom' → Nat
  | .Atom _ => 0
  | .Infinity => 0
  | .Bot => 1
  | .Top => 2
  | .Dot => 3
  | .Dot2 => 4
  | .Dot3 => 5
  | .Semicolon => 6
  | .Slash => 7
  | .Backslash => 8
  | .Not => 9
  | .And => 10
  | .Or => 11
  | .Mem => 12
  | .NotMem => 13
  | .Arrow => 14
  | .Arrow2 => 15
  | .ArrowSub => 16
  | .Arrow2Sub => 17
  | .Colon => 18
  | .ColonSub => 19
  | .Sub => 20
  | .Sup => 21
  | .Assign => 22
  | .Equal => 23
  | .EqualSub => 24
  | .NotEqual => 25
  | .Less => 26
  | .Greater => 27
  | .LessEqual => 28
  | .GreaterEqual => 29
  | .Equiv => 30
  | .EquivSub => 31
  | .Approx => 32
  | .ApproxSub => 33
  | .Sim => 34
  | .SimSub => 35
  | .SqArrow => 36
  | .SqArrowSub => 37
  | .SqArrowStar => 38
  | .SqArrowStarSub => 39
  | .Prec => 40
  | .Succ => 41
  | .PrecSub => 42
  | .SuccSub => 43
  | .Turnstile => 44
  | .TurnstileSub => 45
  | .Tilesturn => 46
  | .TilesturnSub => 47
  | .Quest => 48
  | .Star => 49
  | .Iter => 50
  | .Plus => 51
  | .Minus => 52
  | .PlusMinus => 53
  | .MinusPlus => 54
  | .Times => 55
  | .Comma => 56
  | .Cat => 57
  | .Bar => 58
  | .BigAnd => 59
  | .BigOr => 60
  | .BigForall => 61
  | .BigExists => 62
  | .BigAdd => 63
  | .BigMul => 64
  | .BigCat => 65
  | .LParen => 66
  | .RParen => 67
  | .LBrack => 68
  | .RBrack => 69
  | .LBrace => 70
  | .RBrace => 71

/-- OCaml's polymorphic `compare` on `atom'`: constant constructors (immediate values, in declaration order) come before
the only non-constant constructor `Atom of string`, and two `Atom`s compare by their strings. -/
def compare' (a b : Atom') : Ordering :=
  match a, b with
  | .Atom s1, .Atom s2 => Ord.compare s1 s2
  | .Atom _, _ => .gt
  | _, .Atom _ => .lt
  | a, b => Ord.compare (constIdx a) (constIdx b)

/-- OCaml: `Atom.compare`. -/
def compare (atom1 atom2 : Atom) : Ordering := compare' atom1.it atom2.it

/-- OCaml: `Atom.to_string` (concrete syntax of the atom). -/
def to_string' : Atom' → String
  | .Atom id => id
  | .Infinity => "infinity"
  | .Bot => "_|_"
  | .Top => "^|^"
  | .Dot => "."
  | .Dot2 => ".."
  | .Dot3 => "..."
  | .Semicolon => ";"
  | .Slash => "/"
  | .Backslash => "\\"
  | .Mem => "<-"
  | .NotMem => "</-"
  | .Arrow => "->"
  | .Arrow2 => "=>"
  | .ArrowSub => "->_"
  | .Arrow2Sub => "=>_"
  | .Colon => ":"
  | .ColonSub => ":_"
  | .Sub => "<:"
  | .Sup => ":>"
  | .Assign => ":="
  | .Equal => "="
  | .EqualSub => "=_"
  | .NotEqual => "=/="
  | .Less => "<"
  | .Greater => ">"
  | .LessEqual => "<="
  | .GreaterEqual => ">="
  | .Equiv => "=="
  | .EquivSub => "==_"
  | .Approx => "~~"
  | .ApproxSub => "~~_"
  | .Sim => "~"
  | .SimSub => "~_"
  | .SqArrow => "~>"
  | .SqArrowSub => "~>_"
  | .SqArrowStar => "~>*"
  | .SqArrowStarSub => "~>*_"
  | .Prec => "<<"
  | .Succ => ">>"
  | .PrecSub => "<<_"
  | .SuccSub => ">>_"
  | .Tilesturn => "-|"
  | .Turnstile => "|-"
  | .TilesturnSub => "-|_"
  | .TurnstileSub => "|-_"
  | .Quest => "^?"
  | .Star => "^*"
  | .Iter => "^+"
  | .Plus => "+"
  | .Minus => "-"
  | .PlusMinus => "+-"
  | .MinusPlus => "-+"
  | .Times => "*"
  | .Not => "~"
  | .And => "/\\"
  | .Or => "\\/"
  | .Comma => ","
  | .Cat => "++"
  | .Bar => "|"
  | .BigAnd => "(/\\)"
  | .BigOr => "(\\/)"
  | .BigForall => "(!)"
  | .BigExists => "(?)"
  | .BigAdd => "(+)"
  | .BigMul => "(*)"
  | .BigCat => "(++)"
  | .LParen => "("
  | .LBrack => "["
  | .LBrace => "{"
  | .RParen => ")"
  | .RBrack => "]"
  | .RBrace => "}"
def to_string (atom : Atom) : String := to_string' atom.it

end SpecTec.Xl.Atom

/-! # Mixfix operators (OCaml `Xl.Mixop`)

Port of `spectec/src/xl/mixop.ml`.
-/

namespace SpecTec.Xl.Mixop
open SpecTec.Xl

abbrev Atom := SpecTec.Xl.Atom.Atom

/-- OCaml: `type 'a mixop`. -/
inductive Mixop (α : Type) where
  | Arg (x : α)
  | Atom (atom : Atom)
  | Brack (l : Atom) (mixop : Mixop α) (r : Atom)
  | Infix (mixop1 : Mixop α) (atom : Atom) (mixop2 : Mixop α)
  | Seq (mixops : List (Mixop α))

mutual
def beq_mixop [BEq α] (u v : Mixop α) : Bool :=
  match u with
  | .Arg x => (match v with | .Arg x' => x == x' | _ => false)
  | .Atom atom => (match v with | .Atom atom' => atom == atom' | _ => false)
  | .Brack l mixop r => (match v with | .Brack l' mixop' r' => l == l' && beq_mixop mixop mixop' && r == r' | _ => false)
  | .Infix mixop1 atom mixop2 => (match v with | .Infix mixop1' atom' mixop2' => beq_mixop mixop1 mixop1' && atom == atom' && beq_mixop mixop2 mixop2' | _ => false)
  | .Seq mixops => (match v with | .Seq mixops' => beq_mixops mixops mixops' | _ => false)
termination_by structural u
def beq_mixops [BEq α] (u v : List (Mixop α)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_mixop x x' && beq_mixops xs xs' | _ => false)
termination_by structural u
end

/-- OCaml: the local operator `(++)` on `atom list list`: glue the last group of the first to the first group of the
second. (OCaml fails on empty lists; `flatten` never produces them, see `flatten_ne_nil`.) -/
def cat (atomss1 atomss2 : List (List Atom)) : List (List Atom) :=
  match atomss1.reverse, atomss2 with
  | [], _ => atomss2
  | _, [] => atomss1
  | atoms1 :: atomss1r, atoms2 :: atomss2' => atomss1r.reverse ++ [atoms1 ++ atoms2] ++ atomss2'

def flatten : Mixop α → List (List Atom)
  | .Arg _ => [[], []]
  | .Atom atom => [[atom]]
  | .Brack l mixop r => cat (cat [[l]] (flatten mixop)) [[r]]
  | .Infix mixop1 atom mixop2 => cat (cat (flatten mixop1) [[atom]]) (flatten mixop2)
  | .Seq mixops => (mixops.map (fun m => flatten m)).foldl cat [[]]
termination_by m => sizeOf m

/-- OCaml: `List.compare cmp`: lexicographic, a proper prefix is smaller. -/
def list_compare (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with
    | .eq => list_compare cmp as bs
    | o => o

def compare (mixop1 : Mixop α) (mixop2 : Mixop β) : Ordering :=
  list_compare (list_compare Atom.compare) (flatten mixop1) (flatten mixop2)

def eq (mixop1 : Mixop α) (mixop2 : Mixop β) : Bool :=
  compare mixop1 mixop2 == .eq

def to_string_with (f : α → String) (s : String) : Mixop α → String
  | .Arg x => f x
  | .Seq mixops => s.intercalate (mixops.map (fun m => to_string_with f s m))
  | .Atom atom => Atom.to_string atom
  | .Brack l mixop r => Atom.to_string l ++ to_string_with f s mixop ++ Atom.to_string r
  | .Infix mixop1 atom mixop2 => to_string_with f s mixop1 ++ Atom.to_string atom ++ to_string_with f s mixop2
termination_by m => sizeOf m

def is_arg : Mixop α → Bool
  | .Arg _ => true
  | _ => false

def to_string (mixop : Mixop α) : String :=
  match mixop with
  | .Seq (.Atom a :: tail) => if tail.all is_arg then Atom.to_string a else to_string_with (fun _ => "%") "" mixop
  | mixop => to_string_with (fun _ => "%") "" mixop

end SpecTec.Xl.Mixop

/-! # Boolean operators (OCaml `Xl.Bool`)

Port of `spectec/src/xl/bool.ml`.
OCaml uses polymorphic variants (`` `BoolT ``, `` `NotOp ``, ...) that are unioned with `Xl.Num`'s in EL / IL
(`optyp = [Bool.typ | Num.typ]`). In Lean each family is a plain inductive and the unions are explicit sum types
declared next to the ASTs that use them (`Optyp`, `Unop`, `Binop`, `Cmpop` of the IL below).
-/

namespace SpecTec.Xl.Bool

inductive Typ | BoolT
  deriving DecidableEq
inductive Unop | NotOp
  deriving DecidableEq
inductive Binop | AndOp | OrOp | ImplOp | EquivOp
  deriving DecidableEq
inductive Cmpop | EqOp | NeOp
  deriving DecidableEq

/-- OCaml: `string_of_bool`. -/
def to_string (b : Bool) : String := if b then "true" else "false"

def string_of_unop : Unop → String
  | .NotOp => "~"

def string_of_binop : Binop → String
  | .AndOp => "/\\"
  | .OrOp => "\\/"
  | .ImplOp => "=>"
  | .EquivOp => "<=>"

def string_of_cmpop : Cmpop → String
  | .EqOp => "="
  | .NeOp => "=/="

end SpecTec.Xl.Bool

/-! # Numbers and numeric operators (OCaml `Xl.Num`)

Port of `spectec/src/xl/num.ml`.

The types and the operator metadata. `to_string` is in `Backend/Lean/Il_print.lean`, its only user (so that the IL,
which only needs the types, does not depend on the backend's `%.17g` printer); the arithmetic of num.ml (`cvt`, `bin`, `cmp`, ...) is not ported: the
Lean backend never evaluates IL expressions.

Representation: OCaml uses Zarith `Z.t` for both `` `Nat `` and `` `Int `` and `Q.t` for `` `Rat ``.
Here `` `Nat `` carries a Lean `Nat` (the OCaml invariant "non-negative" becomes a type invariant), `` `Int `` an `Int`,
`` `Rat `` a `Q` (below), `` `Real `` a `Float` (IEEE double, like OCaml's `float`).

`Q` mirrors Zarith's `Q.t = { num : Z.t; den : Z.t }` and NOT core `Rat`: Zarith has the three special values `1/0` (inf),
`-1/0` (-inf) and `0/0` (undef), which are reachable (e.g. `0 ^ -1` on rationals) and printed as such. Zarith's normal
form is: `den ≥ 0`, `gcd num den = 1` when `den > 0`, and `num ∈ {-1, 0, 1}` when `den = 0`. OCaml's structural `=` on
`Q.t` is therefore the derived equality on this structure (so `0/0 = 0/0` is true, unlike `Q.equal`).
No operation on `Q` is ported: the Lean backend only prints numbers (`Xl.Num.to_string`, `Render.render_num`).
-/

namespace SpecTec.Xl.Num

/-- Zarith `Q.t` (see the file header for the normal form). -/
structure Q where
  num : _root_.Int
  den : _root_.Nat
  deriving DecidableEq

inductive Num where
  | Nat (n : _root_.Nat)
  | Int (i : _root_.Int)
  | Rat (q : Q)
  | Real (r : Float)

inductive Typ | NatT | IntT | RatT | RealT
  deriving DecidableEq

inductive Unop | PlusOp | MinusOp
  deriving DecidableEq
inductive Binop | AddOp | SubOp | MulOp | DivOp | ModOp | PowOp
  deriving DecidableEq
inductive Cmpop | LtOp | GtOp | LeOp | GeOp
  deriving DecidableEq

/-- OCaml's polymorphic `=` on `num`. NOTE: on `` `Real `` this is IEEE equality of OCaml's structural `=`
(`nan <> nan`, `0.0 = -0.0`), which is what Lean's `Float` `==` implements. -/
instance : BEq Num where
  beq
    | .Nat a, .Nat b => a == b
    | .Int a, .Int b => a == b
    | .Rat a, .Rat b => a == b
    | .Real a, .Real b => a == b
    | _, _ => false

def string_of_typ : Typ → String
  | .NatT => "nat"
  | .IntT => "int"
  | .RatT => "rat"
  | .RealT => "real"

def string_of_unop : Unop → String
  | .PlusOp => "+"
  | .MinusOp => "-"

def string_of_binop : Binop → String
  | .AddOp => "+"
  | .SubOp => "-"
  | .MulOp => "*"
  | .DivOp => "/"
  | .ModOp => "\\"
  | .PowOp => "^"

def string_of_cmpop : Cmpop → String
  | .LtOp => "<"
  | .GtOp => ">"
  | .LeOp => "<="
  | .GeOp => ">="

end SpecTec.Xl.Num

/-! # The IL (OCaml `Il.Ast`)

Port of `spectec/src/il/ast.ml` (the internal language: output of elaboration, input and output of every middle-end
pass, input of the backends).

Conventions: OCaml type `foo` becomes `Foo`, constructors keep their OCaml names.
* A phrase type that takes part in recursion (`typ`, `exp`, `path`, `sym`, `arg`, `param`, `prem`, `def`) is a
  single-constructor inductive `Foo.mk (it : Foo') (at_ : Region) [(note : Typ)]` with accessors `.it`, `.at_`, `.note`
  (those that the backend uses).
  Anonymous-constructor syntax `⟨it, at_⟩` / `⟨it, at_, note⟩` builds and matches them.
* Non-recursive phrase types (`deftyp`, `inst`, `rule`, `clause`, `prod`, `hintdef`) are `Phrase Foo'`.
* Tuple types stay tuples, so OCaml patterns carry over literally: `(atom, (t, qs, prems), hints)`.
* Lean checks the mutual blocks in dependency order; the declarations below are split into the strongly connected
  components of the OCaml `type ... and ...` chain (smaller blocks elaborate much faster and give smaller induction
  principles).
-/

namespace SpecTec.Il.Ast
open SpecTec.Util.Source
open SpecTec.Xl

/-! ## Terminals -/

abbrev Num := Num.Num
abbrev Text := String
/-- OCaml: `type id = string phrase` (called `Ident` because `Id` is Lean's identity monad). -/
abbrev Ident := Phrase String
abbrev Atom := Atom.Atom
/-- OCaml: `type mixop = unit Mixop.mixop`. -/
abbrev Mixop := Mixop.Mixop Unit

abbrev Numtyp := Num.Typ
/-- OCaml: `optyp = [Bool.typ | Num.typ]`. -/
inductive Optyp | bool (t : Bool.Typ) | num (t : Num.Typ)
  deriving DecidableEq
/-- OCaml: `unop = [Bool.unop | Num.unop]`. -/
inductive Unop | bool (op : Bool.Unop) | num (op : Num.Unop)
  deriving DecidableEq
/-- OCaml: `binop = [Bool.binop | Num.binop]`. -/
inductive Binop | bool (op : Bool.Binop) | num (op : Num.Binop)
  deriving DecidableEq
/-- OCaml: `cmpop = [Bool.cmpop | Num.cmpop]`. -/
inductive Cmpop | bool (op : Bool.Cmpop) | num (op : Num.Cmpop)
  deriving DecidableEq

/-- OCaml: `check = Unchecked | Checked` (the flag on `CaseE` and `StrE`). -/
inductive Check | Unchecked | Checked
  deriving DecidableEq

/-- The expression of a hint: an EL expression in the OCaml; here only `BoolE b` is kept (`Other` holds the text
`El.Print.string_of_exp` gives for any other expression), because the Lean backend only ever asks whether a hint
expression is `BoolE true` (deviation from the OCaml type: there is no EL AST in this project). -/
inductive HintExp where
  | BoolE (b : Bool)
  | Other (s : String)
  deriving DecidableEq

/-- OCaml: `hint = {hintid : id; hintexp : El.Ast.exp}` (`hintexp` reduced to `HintExp`, see above). -/
structure Hint where
  hintid : Ident
  hintexp : HintExp

/-! ## Iteration, types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual

inductive Iter where
  | Opt                                        -- `?`
  | List                                       -- `*`
  | List1                                      -- `+`
  | ListN (e : Exp) (id : Option Ident)        -- `^` exp

inductive Typ where
  | mk (it : Typ') (at_ : Region)

inductive Typ' where
  | VarT (id : Ident) (args : List Arg)        -- typid( arg* )
  | BoolT                                      -- `bool`
  | NumT (t : Numtyp)                          -- numtyp
  | TextT                                      -- `text`
  | TupT (ets : List (Ident × Typ))            -- (id : typ, ..., id : typ)
  | IterT (t : Typ) (iter : Iter)              -- typ iter

inductive Exp where
  | mk (it : Exp') (at_ : Region) (note : Typ)

inductive Exp' where
  | VarE (id : Ident)                                          -- varid
  | BoolE (b : Bool)                                           -- bool
  | NumE (n : Num)                                             -- num
  | TextE (t : Text)                                           -- text
  | UnE (op : Unop) (t : Optyp) (e : Exp)                      -- unop exp
  | BinE (op : Binop) (t : Optyp) (e1 e2 : Exp)                -- exp binop exp
  | CmpE (op : Cmpop) (t : Optyp) (e1 e2 : Exp)                -- exp cmpop exp
  | TupE (es : List Exp)                                       -- ( exp* )
  | ProjE (e : Exp) (i : Nat)                                  -- exp.i
  | CaseE (op : Mixop) (e : Exp) (c : Check)                   -- atom exp?
  | UncaseE (e : Exp) (op : Mixop)                             -- exp!mixop
  | OptE (eo : Option Exp)                                     -- exp?
  | TheE (e : Exp)                                             -- exp!
  | StrE (efs : List (Atom × Exp)) (c : Check)                 -- { expfield* }
  | DotE (e : Exp) (atom : Atom)                               -- exp.atom
  | CompE (e1 e2 : Exp)                                        -- exp @ exp
  | ListE (es : List Exp)                                      -- [exp ... exp]
  | LiftE (e : Exp)                                            -- exp : _? <: _*
  | MemE (e1 e2 : Exp)                                         -- exp `<-` exp
  | LenE (e : Exp)                                             -- |exp|
  | CatE (e1 e2 : Exp)                                         -- exp :: exp
  | IdxE (e1 e2 : Exp)                                         -- exp[exp]
  | SliceE (e1 e2 e3 : Exp)                                    -- exp[exp : exp]
  | UpdE (e1 : Exp) (p : Path) (e2 : Exp)                      -- exp[path = exp]
  | ExtE (e1 : Exp) (p : Path) (e2 : Exp)                      -- exp[path =.. exp]
  | IfE (e1 e2 e3 : Exp)                                       -- `if` exp exp exp
  | CallE (id : Ident) (args : List Arg)                       -- defid( arg* )
  | IterE (e : Exp) (iterexp : Iter × List (Ident × Exp))      -- exp iter
  | CvtE (e : Exp) (t1 t2 : Numtyp)                            -- exp : typ1 <:> typ2
  | SubE (e : Exp) (t1 t2 : Typ)                               -- exp : typ1 <: typ2

inductive Path where
  | mk (it : Path') (at_ : Region) (note : Typ)

inductive Path' where
  | RootP
  | IdxP (p : Path) (e : Exp)                                  -- path[exp]
  | SliceP (p : Path) (e1 e2 : Exp)                            -- path[exp : exp]
  | DotP (p : Path) (atom : Atom)                              -- path.atom

inductive Sym where
  | mk (it : Sym') (at_ : Region)

inductive Sym' where
  | VarG (id : Ident) (args : List Arg)                        -- gramid( arg* )
  | NumG (n : Int)                                             -- num
  | TextG (s : String)                                         -- text
  | EpsG                                                       -- epsilon
  | SeqG (gs : List Sym)                                       -- sym sym
  | AltG (gs : List Sym)                                       -- sym | sym
  | RangeG (g1 g2 : Sym)                                       -- sym | ... | sym
  | IterG (g : Sym) (iterexp : Iter × List (Ident × Exp))      -- sym iter
  | AttrG (e : Exp) (g : Sym)                                  -- exp : sym

inductive Arg where
  | mk (it : Arg') (at_ : Region)

inductive Arg' where
  | ExpA (e : Exp)                                             -- exp
  | TypA (t : Typ)                                             -- `syntax` typ
  | DefA (id : Ident)                                          -- `def` defid
  | GramA (g : Sym)                                            -- `grammar` sym

end

/-- OCaml: `expfield = atom * exp`. -/
abbrev Expfield := Atom × Exp
/-- OCaml: `iterexp = iter * (id * exp) list`. -/
abbrev Iterexp := Iter × List (Ident × Exp)

/-! ## Parameters / quantifiers -/

mutual
inductive Param where
  | mk (it : Param') (at_ : Region)

inductive Param' where
  | ExpP (id : Ident) (t : Typ)                                -- varid : typ
  | TypP (id : Ident)                                          -- `syntax` varid
  | DefP (id : Ident) (ps : List Param) (t : Typ)              -- `def` defid params : typ
  | GramP (id : Ident) (ps : List Param) (t : Typ)             -- `grammar` gramid param : typ
end

/-- OCaml: `quant = param`. -/
abbrev Quant := Param

/-! ## Premises -/

mutual
inductive Prem where
  | mk (it : Prem') (at_ : Region)

inductive Prem' where
  | RulePr (id : Ident) (args : List Arg) (op : Mixop) (e : Exp)   -- premise
  | IfPr (e : Exp)                                                 -- side condition
  | LetPr (qs : List Quant) (e1 e2 : Exp)                          -- binding
  | ElsePr                                                         -- otherwise
  | IterPr (pr : Prem) (iterexp : Iterexp)                         -- iteration
  | NegPr (pr : Prem)                                              -- negated premise
end

/-! ## Type definitions -/

/-- OCaml: `typfield = atom * (typ * quant list * prem list) * hint list` (record field). -/
abbrev Typfield := Atom × (Typ × List Quant × List Prem) × List Hint
/-- OCaml: `typcase = mixop * (typ * quant list * prem list) * hint list` (variant case). -/
abbrev Typcase := Mixop × (Typ × List Quant × List Prem) × List Hint

inductive Deftyp' where
  | AliasT (t : Typ)                           -- type alias
  | StructT (tfs : List Typfield)              -- record type
  | VariantT (tcs : List Typcase)              -- variant type

abbrev Deftyp := Phrase Deftyp'

/-! ## Definitions -/

inductive Inst' where
  | InstD (qs : List Quant) (args : List Arg) (dt : Deftyp)        -- family instance clause
abbrev Inst := Phrase Inst'

inductive Rule' where
  | RuleD (id : Ident) (qs : List Quant) (op : Mixop) (e : Exp) (prems : List Prem)   -- relation rule
abbrev Rule := Phrase Rule'

inductive Clause' where
  | DefD (qs : List Quant) (args : List Arg) (e : Exp) (prems : List Prem)            -- definition clause
abbrev Clause := Phrase Clause'

inductive Prod' where
  | ProdD (qs : List Quant) (g : Sym) (e : Exp) (prems : List Prem)                   -- grammar production
abbrev Prod := Phrase Prod'

inductive Hintdef' where
  | TypH (id : Ident) (hints : List Hint)
  | RelH (id : Ident) (hints : List Hint)
  | DecH (id : Ident) (hints : List Hint)
  | GramH (id : Ident) (hints : List Hint)
  | RuleH (id1 id2 : Ident) (hints : List Hint)
abbrev Hintdef := Phrase Hintdef'

mutual
inductive Def where
  | mk (it : Def') (at_ : Region)

inductive Def' where
  | TypD (id : Ident) (ps : List Param) (insts : List Inst)                           -- syntax type (family)
  | RelD (id : Ident) (ps : List Param) (op : Mixop) (t : Typ) (rules : List Rule)    -- relation
  | DecD (id : Ident) (ps : List Param) (t : Typ) (clauses : List Clause)             -- definition
  | GramD (id : Ident) (ps : List Param) (t : Typ) (prods : List Prod)                -- grammar
  | RecD (ds : List Def)                                                              -- recursive
  | HintD (hd : Hintdef)
end

/-! ## Scripts -/

abbrev Script := List Def

/-! ## Accessors for the phrase-like inductives (OCaml: `x.it`, `x.at`, `x.note`) -/

def Typ.it : Typ → Typ' | .mk it _ => it
def Typ.at_ : Typ → Region | .mk _ at_ => at_
def Exp.it : Exp → Exp' | .mk it _ _ => it
def Exp.at_ : Exp → Region | .mk _ at_ _ => at_
def Exp.note : Exp → Typ | .mk _ _ note => note
def Path.it : Path → Path' | .mk it _ _ => it
def Path.note : Path → Typ | .mk _ _ note => note
def Sym.it : Sym → Sym' | .mk it _ => it
def Arg.it : Arg → Arg' | .mk it _ => it
def Param.it : Param → Param' | .mk it _ => it
def Param.at_ : Param → Region | .mk _ at_ => at_
def Prem.it : Prem → Prem' | .mk it _ => it
def Def.it : Def → Def' | .mk it _ => it
def Def.at_ : Def → Region | .mk _ at_ => at_

/-! ## `Inhabited` instances (OCaml's polymorphic `=`, which also compares regions and notes, is `beq_*` at the
end of this file; the semantic equality that ignores regions and notes is `SpecTec.Il.Eq`, `Backend/Lean/Il_eq.lean`) -/

instance : Inhabited Typ := ⟨.mk .BoolT no_region⟩
instance : Inhabited Exp := ⟨.mk (.BoolE false) no_region default⟩
instance : Inhabited Clause' := ⟨.DefD [] [] default []⟩

end SpecTec.Il.Ast

/-! # Structural equality on the IL (OCaml's polymorphic `=`)

Total structural equality on the IL AST (`spectec/src/il/ast.ml`), equal to OCaml's polymorphic `=` on IL values
(regions, type notes, atom info and hints included). This is NOT `Il.Eq` (the equality modulo regions and notes). The
Lean backend uses it where the OCaml compares IL values with `=` (`Whole_file_analyses`).

Why this part exists (no OCaml counterpart other than the `=` primitive itself): on mutual / nested inductives Lean
implements derived `BEq` with `partial def`s, which compute correctly but are OPAQUE in proofs (`decide`, `rfl`, `simp` cannot look inside `a == b`,
not even on closed terms: `example : ((⟨.BoolT, default⟩ : Typ) == ⟨.BoolT, default⟩) = true := by decide` fails). The
functions below are the same comparison (same truth table; `Num.Real` payloads with IEEE `==`), written by structural
recursion, so they reduce in the kernel and have equation lemmas. They are written by hand and must be kept in sync
with the declarations above.

Shape of the definitions:
* one function `beq_<type>` per AST type that `Whole_file_analyses` compares or that occurs in one (types and what
  they contain: expressions, paths, symbols, arguments, parameters, iterations), in the order (and in the strongly
  connected components) of the declarations above (the others and the sanity lemmas are pruned: see commit 5988846b5);
* one function per nested container type that contains AST values (`List Exp` ↦ `beq_exps`, `Option Exp` ↦
  `beq_exp_opt`, `Ident × Typ` ↦ `beq_typbind`, `Iterexp` ↦ `beq_iterexp`, …): structural recursion over a nested
  inductive needs them, and they are exactly `List.beq` / `Option.beq` / the `Prod` equality specialised to the element
  comparison;
* a multi-constructor type is matched on the first argument, then (per constructor) on the second: linear, not
  quadratic, in the number of constructors; leaf fields (identifiers, atoms, regions, operators, numbers) use `==`.

Deviations: none in behaviour.
-/

namespace SpecTec.Il.Ast
open SpecTec.Xl

/-! ### Iteration, types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual
def beq_iter (u v : Iter) : Bool :=
  match u with
  | .Opt => (match v with | .Opt => true | _ => false)
  | .List => (match v with | .List => true | _ => false)
  | .List1 => (match v with | .List1 => true | _ => false)
  | .ListN e id => (match v with | .ListN e' id' => beq_exp e e' && id == id' | _ => false)
termination_by structural u
def beq_typ (u v : Typ) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_typ' it it' && at_ == at_'
termination_by structural u
def beq_typ' (u v : Typ') : Bool :=
  match u with
  | .VarT id args => (match v with | .VarT id' args' => id == id' && beq_args args args' | _ => false)
  | .BoolT => (match v with | .BoolT => true | _ => false)
  | .NumT t => (match v with | .NumT t' => t == t' | _ => false)
  | .TextT => (match v with | .TextT => true | _ => false)
  | .TupT ets => (match v with | .TupT ets' => beq_typbinds ets ets' | _ => false)
  | .IterT t iter => (match v with | .IterT t' iter' => beq_typ t t' && beq_iter iter iter' | _ => false)
termination_by structural u
def beq_args (u v : List Arg) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_arg x x' && beq_args xs xs' | _ => false)
termination_by structural u
def beq_typbind (u v : Ident × Typ) : Bool :=
  match u, v with
  | (x1, x2), (x1', x2') => x1 == x1' && beq_typ x2 x2'
termination_by structural u
def beq_typbinds (u v : List (Ident × Typ)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_typbind x x' && beq_typbinds xs xs' | _ => false)
termination_by structural u
def beq_exp (u v : Exp) : Bool :=
  match u, v with
  | .mk it at_ note, .mk it' at_' note' => beq_exp' it it' && at_ == at_' && beq_typ note note'
termination_by structural u
def beq_exp' (u v : Exp') : Bool :=
  match u with
  | .VarE id => (match v with | .VarE id' => id == id' | _ => false)
  | .BoolE b => (match v with | .BoolE b' => b == b' | _ => false)
  | .NumE n => (match v with | .NumE n' => n == n' | _ => false)
  | .TextE t => (match v with | .TextE t' => t == t' | _ => false)
  | .UnE op t e => (match v with | .UnE op' t' e' => op == op' && t == t' && beq_exp e e' | _ => false)
  | .BinE op t e1 e2 => (match v with | .BinE op' t' e1' e2' => op == op' && t == t' && beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .CmpE op t e1 e2 => (match v with | .CmpE op' t' e1' e2' => op == op' && t == t' && beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .TupE es => (match v with | .TupE es' => beq_exps es es' | _ => false)
  | .ProjE e i => (match v with | .ProjE e' i' => beq_exp e e' && i == i' | _ => false)
  | .CaseE op e c => (match v with | .CaseE op' e' c' => SpecTec.Xl.Mixop.beq_mixop op op' && beq_exp e e' && c == c' | _ => false)
  | .UncaseE e op => (match v with | .UncaseE e' op' => beq_exp e e' && SpecTec.Xl.Mixop.beq_mixop op op' | _ => false)
  | .OptE eo => (match v with | .OptE eo' => beq_exp_opt eo eo' | _ => false)
  | .TheE e => (match v with | .TheE e' => beq_exp e e' | _ => false)
  | .StrE efs c => (match v with | .StrE efs' c' => beq_expfields efs efs' && c == c' | _ => false)
  | .DotE e atom => (match v with | .DotE e' atom' => beq_exp e e' && atom == atom' | _ => false)
  | .CompE e1 e2 => (match v with | .CompE e1' e2' => beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .ListE es => (match v with | .ListE es' => beq_exps es es' | _ => false)
  | .LiftE e => (match v with | .LiftE e' => beq_exp e e' | _ => false)
  | .MemE e1 e2 => (match v with | .MemE e1' e2' => beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .LenE e => (match v with | .LenE e' => beq_exp e e' | _ => false)
  | .CatE e1 e2 => (match v with | .CatE e1' e2' => beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .IdxE e1 e2 => (match v with | .IdxE e1' e2' => beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .SliceE e1 e2 e3 => (match v with | .SliceE e1' e2' e3' => beq_exp e1 e1' && beq_exp e2 e2' && beq_exp e3 e3' | _ => false)
  | .UpdE e1 p e2 => (match v with | .UpdE e1' p' e2' => beq_exp e1 e1' && beq_path p p' && beq_exp e2 e2' | _ => false)
  | .ExtE e1 p e2 => (match v with | .ExtE e1' p' e2' => beq_exp e1 e1' && beq_path p p' && beq_exp e2 e2' | _ => false)
  | .IfE e1 e2 e3 => (match v with | .IfE e1' e2' e3' => beq_exp e1 e1' && beq_exp e2 e2' && beq_exp e3 e3' | _ => false)
  | .CallE id args => (match v with | .CallE id' args' => id == id' && beq_args args args' | _ => false)
  | .IterE e iterexp => (match v with | .IterE e' iterexp' => beq_exp e e' && beq_iterexp iterexp iterexp' | _ => false)
  | .CvtE e t1 t2 => (match v with | .CvtE e' t1' t2' => beq_exp e e' && t1 == t1' && t2 == t2' | _ => false)
  | .SubE e t1 t2 => (match v with | .SubE e' t1' t2' => beq_exp e e' && beq_typ t1 t1' && beq_typ t2 t2' | _ => false)
termination_by structural u
def beq_exps (u v : List Exp) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_exp x x' && beq_exps xs xs' | _ => false)
termination_by structural u
def beq_exp_opt (u v : Option Exp) : Bool :=
  match u with
  | none => (match v with | none => true | _ => false)
  | some x => (match v with | some x' => beq_exp x x' | _ => false)
termination_by structural u
def beq_expfield (u v : Atom × Exp) : Bool :=
  match u, v with
  | (x1, x2), (x1', x2') => x1 == x1' && beq_exp x2 x2'
termination_by structural u
def beq_expfields (u v : List (Atom × Exp)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_expfield x x' && beq_expfields xs xs' | _ => false)
termination_by structural u
def beq_iterbind (u v : Ident × Exp) : Bool :=
  match u, v with
  | (x1, x2), (x1', x2') => x1 == x1' && beq_exp x2 x2'
termination_by structural u
def beq_iterbinds (u v : List (Ident × Exp)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_iterbind x x' && beq_iterbinds xs xs' | _ => false)
termination_by structural u
def beq_iterexp (u v : Iter × List (Ident × Exp)) : Bool :=
  match u, v with
  | (x1, x2), (x1', x2') => beq_iter x1 x1' && beq_iterbinds x2 x2'
termination_by structural u
def beq_path (u v : Path) : Bool :=
  match u, v with
  | .mk it at_ note, .mk it' at_' note' => beq_path' it it' && at_ == at_' && beq_typ note note'
termination_by structural u
def beq_path' (u v : Path') : Bool :=
  match u with
  | .RootP => (match v with | .RootP => true | _ => false)
  | .IdxP p e => (match v with | .IdxP p' e' => beq_path p p' && beq_exp e e' | _ => false)
  | .SliceP p e1 e2 => (match v with | .SliceP p' e1' e2' => beq_path p p' && beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .DotP p atom => (match v with | .DotP p' atom' => beq_path p p' && atom == atom' | _ => false)
termination_by structural u
def beq_sym (u v : Sym) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_sym' it it' && at_ == at_'
termination_by structural u
def beq_sym' (u v : Sym') : Bool :=
  match u with
  | .VarG id args => (match v with | .VarG id' args' => id == id' && beq_args args args' | _ => false)
  | .NumG n => (match v with | .NumG n' => n == n' | _ => false)
  | .TextG s => (match v with | .TextG s' => s == s' | _ => false)
  | .EpsG => (match v with | .EpsG => true | _ => false)
  | .SeqG gs => (match v with | .SeqG gs' => beq_syms gs gs' | _ => false)
  | .AltG gs => (match v with | .AltG gs' => beq_syms gs gs' | _ => false)
  | .RangeG g1 g2 => (match v with | .RangeG g1' g2' => beq_sym g1 g1' && beq_sym g2 g2' | _ => false)
  | .IterG g iterexp => (match v with | .IterG g' iterexp' => beq_sym g g' && beq_iterexp iterexp iterexp' | _ => false)
  | .AttrG e g => (match v with | .AttrG e' g' => beq_exp e e' && beq_sym g g' | _ => false)
termination_by structural u
def beq_syms (u v : List Sym) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_sym x x' && beq_syms xs xs' | _ => false)
termination_by structural u
def beq_arg (u v : Arg) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_arg' it it' && at_ == at_'
termination_by structural u
def beq_arg' (u v : Arg') : Bool :=
  match u with
  | .ExpA e => (match v with | .ExpA e' => beq_exp e e' | _ => false)
  | .TypA t => (match v with | .TypA t' => beq_typ t t' | _ => false)
  | .DefA id => (match v with | .DefA id' => id == id' | _ => false)
  | .GramA g => (match v with | .GramA g' => beq_sym g g' | _ => false)
termination_by structural u
end

/-! ### Parameters / quantifiers -/

mutual
def beq_param (u v : Param) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_param' it it' && at_ == at_'
termination_by structural u
def beq_param' (u v : Param') : Bool :=
  match u with
  | .ExpP id t => (match v with | .ExpP id' t' => id == id' && beq_typ t t' | _ => false)
  | .TypP id => (match v with | .TypP id' => id == id' | _ => false)
  | .DefP id ps t => (match v with | .DefP id' ps' t' => id == id' && beq_params ps ps' && beq_typ t t' | _ => false)
  | .GramP id ps t => (match v with | .GramP id' ps' t' => id == id' && beq_params ps ps' && beq_typ t t' | _ => false)
termination_by structural u
def beq_params (u v : List Param) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_param x x' && beq_params xs xs' | _ => false)
termination_by structural u
end

end SpecTec.Il.Ast

/-! ## `BEq` instances (OCaml's polymorphic `=`) -/

namespace SpecTec.Il.Ast
instance : BEq Param := ⟨beq_param⟩
end SpecTec.Il.Ast
