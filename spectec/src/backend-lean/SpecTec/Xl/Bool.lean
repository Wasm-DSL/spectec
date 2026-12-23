/-
Port of `spectec/src/xl/bool.ml`.
OCaml uses polymorphic variants (`` `BoolT ``, `` `NotOp ``, ...) that are unioned with `Xl.Num`'s in EL / IL
(`optyp = [Bool.typ | Num.typ]`). In Lean each family is a plain inductive and the unions are explicit sum types
declared next to the ASTs that use them (see `SpecTec.Xl.Op`).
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
