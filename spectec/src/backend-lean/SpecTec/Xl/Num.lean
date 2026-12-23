/-
Port of `spectec/src/xl/num.ml`.

The types and the operator metadata. `to_string` is in `SpecTec.Xl.NumOps` (so that the ASTs, which only need the
types, do not depend on `Util/OCamlFloat.lean`); the arithmetic of num.ml (`cvt`, `bin`, `cmp`, ...) is not ported: the
Lean backend never evaluates IL expressions.

Representation: OCaml uses Zarith `Z.t` for both `` `Nat `` and `` `Int `` and `Q.t` for `` `Rat ``.
Here `` `Nat `` carries a Lean `Nat` (the OCaml invariant "non-negative" becomes a type invariant), `` `Int `` an `Int`,
`` `Rat `` a `Q` (below), `` `Real `` a `Float` (IEEE double, like OCaml's `float`).

`Q` mirrors Zarith's `Q.t = { num : Z.t; den : Z.t }` and NOT core `Rat`: Zarith has the three special values `1/0` (inf),
`-1/0` (-inf) and `0/0` (undef), which are reachable (e.g. `0 ^ -1` on rationals) and printed as such. Zarith's normal
form is: `den ≥ 0`, `gcd num den = 1` when `den > 0`, and `num ∈ {-1, 0, 1}` when `den = 0`. OCaml's structural `=` on
`Q.t` is therefore the derived equality on this structure (so `0/0 = 0/0` is true, unlike `Q.equal`).
No operation on `Q` is ported: the Lean backend only prints numbers (`Xl.NumOps.to_string`, `Render.render_num`).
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
