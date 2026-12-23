/-
Port of `spectec/src/xl/bool.ml`.
OCaml uses polymorphic variants (`` `BoolT ``, `` `NotOp ``, ...) that are unioned with `Xl.Num`'s in EL / IL
(`optyp = [Bool.typ | Num.typ]`). In Lean each family is a plain inductive and the unions are explicit sum types
declared next to the ASTs that use them (see `SpecTec.Xl.Op`).
-/
namespace SpecTec.Xl.Bool

inductive Typ | BoolT
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited
inductive Unop | NotOp
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited
inductive Binop | AndOp | OrOp | ImplOp | EquivOp
  deriving DecidableEq, Repr, Hashable, Inhabited
inductive Cmpop | EqOp | NeOp
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited

/-- OCaml: `string_of_bool`. -/
def to_string (b : Bool) : String := if b then "true" else "false"

def string_of_typ : Typ → String
  | .BoolT => "bool"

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

def un (op : Unop) (b : Bool) : Bool :=
  match op with
  | .NotOp => !b

def bin (op : Binop) (b1 b2 : Bool) : Bool :=
  match op with
  | .AndOp => b1 && b2
  | .OrOp => b1 || b2
  | .ImplOp => !b1 || b2
  | .EquivOp => b1 == b2

/-- Partial evaluation of a boolean operator on possibly-unknown arguments
(`of_` projects an argument to a boolean if it is a literal, `to_` injects). -/
def bin_partial (op : Binop) (arg1 arg2 : α) (of_ : α → Option Bool) (to_ : Bool → α) : Option α :=
  match op, of_ arg1, of_ arg2 with
  | op, some b1, some b2 => some (to_ (bin op b1 b2))
  | .AndOp, some b1, none => some (if b1 then arg2 else arg1)
  | .AndOp, none, some b2 => some (if b2 then arg1 else arg2)
  | .OrOp, some b1, none => some (if b1 then arg1 else arg2)
  | .OrOp, none, some b2 => some (if b2 then arg2 else arg1)
  | .ImplOp, some b1, none => some (if b1 then arg2 else to_ true)
  | .ImplOp, none, some b2 => if b2 then some arg2 else none
  | .EquivOp, some b1, none => if b1 then some arg2 else none
  | .EquivOp, none, some b2 => if b2 then some arg1 else none
  | _, none, none => none

/-- OCaml: `cmp op x1 x2` with polymorphic equality; here over any type with decidable-style `BEq`. -/
def cmp [BEq α] (op : Cmpop) (x1 x2 : α) : Bool :=
  match op with
  | .EqOp => x1 == x2
  | .NeOp => x1 != x2

/-! ## Sanity lemmas -/

theorem bin_and_comm (a b : Bool) : bin .AndOp a b = bin .AndOp b a := by cases a <;> cases b <;> rfl
theorem bin_or_comm (a b : Bool) : bin .OrOp a b = bin .OrOp b a := by cases a <;> cases b <;> rfl
theorem bin_impl_eq (a b : Bool) : bin .ImplOp a b = (!a || b) := rfl
theorem un_not_involutive (b : Bool) : un .NotOp (un .NotOp b) = b := by cases b <;> rfl
/-- `bin_partial` agrees with `bin` when both arguments are literals. -/
theorem bin_partial_literals (op : Binop) (b1 b2 : Bool) :
    bin_partial op b1 b2 some id = some (bin op b1 b2) := by
  cases op <;> rfl
/-- Soundness of the short-circuit cases: whatever value the unknown argument takes, the result has that meaning. -/
theorem bin_partial_sound_left (op : Binop) (b1 : Bool) (x : Bool) (r : Bool)
    (h : bin_partial op (some b1) none (fun o => o) (fun b => some b) = some (some r)) :
    bin op b1 x = r := by
  cases op <;> cases b1 <;> cases x <;> simp_all [bin_partial, bin]

end SpecTec.Xl.Bool
