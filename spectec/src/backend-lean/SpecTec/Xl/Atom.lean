/-
Port of `spectec/src/xl/atom.ml`.

OCaml: `type atom = (atom', info) note_phrase` where `info = {mutable def : string; mutable case : string}`.
The info record is MUTATED by the elaborator (frontend/elab.ml, two sites) after atoms have been created and shared
between EL and IL. In Lean `Info` is immutable: atoms carry their final info (the JSON writer reads them after elaboration).
-/
import SpecTec.Util.Source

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
