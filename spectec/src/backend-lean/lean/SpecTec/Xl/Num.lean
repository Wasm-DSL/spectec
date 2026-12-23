/-
Port of `spectec/src/xl/num.ml`.

The types and the operator metadata. `to_string` is in `SpecTec.Xl.NumOps` (so that the ASTs, which only need the
types, do not depend on `Util/Zarith.lean`); the arithmetic of num.ml (`cvt`, `bin`, `cmp`, ...) is not ported: the
Lean backend never evaluates IL expressions.

Representation: OCaml uses Zarith `Z.t` for both `` `Nat `` and `` `Int `` and `Q.t` for `` `Rat ``.
Here `` `Nat `` carries a Lean `Nat` (the OCaml invariant "non-negative" becomes a type invariant), `` `Int `` an `Int`,
`` `Rat `` a `Q` (below), `` `Real `` a `Float` (IEEE double, like OCaml's `float`).

`Q` mirrors Zarith's `Q.t = { num : Z.t; den : Z.t }` and NOT core `Rat`: Zarith has the three special values `1/0` (inf),
`-1/0` (-inf) and `0/0` (undef), which are reachable (e.g. `0 ^ -1` on rationals) and printed as such. Zarith's normal
form is: `den ≥ 0`, `gcd num den = 1` when `den > 0`, and `num ∈ {-1, 0, 1}` when `den = 0`. OCaml's structural `=` on
`Q.t` is therefore the derived equality on this structure (so `0/0 = 0/0` is true, unlike `Q.equal`).
All operations on `Q` live in `SpecTec.Util.Zarith` (this file is types only, so that the ASTs do not depend on them).
-/
namespace SpecTec.Xl.Num

/-- Zarith `Q.t` (see the file header for the normal form). -/
structure Q where
  num : _root_.Int
  den : _root_.Nat
  deriving DecidableEq, Repr, Hashable, Inhabited

inductive Num where
  | Nat (n : _root_.Nat)
  | Int (i : _root_.Int)
  | Rat (q : Q)
  | Real (r : Float)
  deriving Repr, Inhabited

inductive Typ | NatT | IntT | RatT | RealT
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- OCaml's polymorphic `compare`/`<` on the polymorphic variant type `typ` orders constant constructors by the hash of
their label, NOT by declaration order: `` `RealT < `IntT < `NatT < `RatT `` (verified against OCaml).
Any port of an OCaml site that uses `compare`, `<`, `max`, `List.sort compare`, `Set`/`Map`
on `numtyp` must use this order. (No `Ord` instance is derived on purpose.) -/
def Typ.ocaml_rank : Typ → _root_.Nat
  | .RealT => 0
  | .IntT => 1
  | .NatT => 2
  | .RatT => 3

def Typ.ocaml_compare (t1 t2 : Typ) : Ordering := compare t1.ocaml_rank t2.ocaml_rank

inductive Unop | PlusOp | MinusOp
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited
inductive Binop | AddOp | SubOp | MulOp | DivOp | ModOp | PowOp
  deriving DecidableEq, Repr, Hashable, Inhabited
inductive Cmpop | LtOp | GtOp | LeOp | GeOp
  deriving DecidableEq, Repr, Hashable, Inhabited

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

/-- Numeric subtyping: `nat <: int <: rat <: real`. -/
def sub (t1 t2 : Typ) : Bool :=
  match t1, t2 with
  | _, .RealT => true
  | .NatT, _ => true
  | .IntT, .RatT => true
  | _, _ => t1 == t2

def to_typ : Num → Typ
  | .Nat _ => .NatT
  | .Int _ => .IntT
  | .Rat _ => .RatT
  | .Real _ => .RealT

def typ_unop (op : Unop) (t1 t2 : Typ) : Bool :=
  match op with
  | .PlusOp | .MinusOp => t1 == t2 && sub .IntT t1

def typ_binop (op : Binop) (t1 t2 t3 : Typ) : Bool :=
  match op with
  | .AddOp | .MulOp => t1 == t2 && t1 == t3
  | .SubOp => t1 == t2 && sub .IntT t3
  | .DivOp => t1 == t2 && sub .RatT t3
  | .ModOp => t1 == t2 && t1 == t3 && sub t1 .IntT
  | .PowOp => t1 == t3 && (t2 == .NatT || t2 == .IntT && sub .RatT t1)

/-! ## Sanity lemmas: numeric subtyping is a partial order (in fact a chain) -/

theorem sub_refl (t : Typ) : sub t t = true := by cases t <;> rfl
theorem sub_trans (t1 t2 t3 : Typ) : sub t1 t2 = true → sub t2 t3 = true → sub t1 t3 = true := by
  cases t1 <;> cases t2 <;> cases t3 <;> simp [sub]
theorem sub_antisymm (t1 t2 : Typ) : sub t1 t2 = true → sub t2 t1 = true → t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [sub]
theorem sub_total (t1 t2 : Typ) : sub t1 t2 = true ∨ sub t2 t1 = true := by
  cases t1 <;> cases t2 <;> simp [sub]

end SpecTec.Xl.Num
