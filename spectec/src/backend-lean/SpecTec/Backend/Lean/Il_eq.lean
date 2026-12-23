/-
Syntactic equality on the IL modulo regions, type notes and hints, with which the backend finds overlapping function
clauses (`remove_overlapping_clauses` in `Types.lean`): a port of OCaml `Il.Eq` (`spectec/src/il/eq.ml` / `eq.mli`),
namespace `SpecTec.Il.Eq`.

The OCaml definitions that spectec-lean uses are ported (same names, same clause order, same fallbacks): the Lean
backend uses `eq_list`, `eq_arg`, `eq_prem` and `eq_exp` (`remove_overlapping_clauses`). The others (`eq_deftyp`,
`eq_typfield`, `eq_typcase`) and the sanity lemmas are pruned (see commit 5988846b5).

What `Il.Eq` compares:
* identifiers by their string, atoms by `Atom.eq` (ignores region and info), mixops by `Mixop.eq` (compares the
  flattened atom groups, ignores the tree shape);
* everything else constructor by constructor, ignoring regions and the type notes of expressions and paths, and the
  hints of type fields / cases;
* EXCEPT where `eq.ml` falls back to OCaml's polymorphic `=` (`| _, _ -> e1.it = e2.it` & co.). The fallback is
  reached for leaf constructors (fine) and for constructors that have no explicit case, which then are compared
  WITH regions, notes and atom info: `IfE` and `NegPr`. This is reproduced exactly.

Deviations / representation choices (all behaviour-preserving):
* OCaml's polymorphic `=` on the IL AST. In Lean the derived `BEq` of the nested mutual AST types (`Il/Ast.lean`) is a
  `partial def` (Lean's deriving handler uses `partial` for nested / mutual types), i.e. an opaque constant about which
  nothing can be proved (not even `(.BoolE true == .BoolE true) = true`). The fallbacks therefore call the total,
  structurally recursive `ocaml_eq_*` functions defined in this file, which compute the same function as the derived
  `==` (field by field, regions, notes and atom info included, IEEE `==` on floats via `Xl.Num`'s `BEq Num`).
* `eq_opt` / `eq_list` / `eq_pair` are heterogeneous (`α → β → Bool`): OCaml's types are the instances `α = β`. The
  generality lets well-founded recursion attach `x ∈ xs` to the elements of the first list (`wf_preprocess` lemmas
  below), so that the OCaml calls `eq_list eq_arg as1 as2` / `eq_list (eq_pair eq_id eq_typ) xts1 xts2` are written
  literally. `eq_opt`'s fallback `xo1 = xo2` (reached only when one side is `None`, where `=` never looks at a
  payload) is written as `none, none => true | _, _ => false`.
* `List.for_all2` (raises `Invalid_argument` on lists of different lengths) is the pure `for_all2` below: in `eq_list`
  it is guarded by the length test, so the raising branch is unreachable.
* Order of definitions: Lean needs declaration before use, so the OCaml `let rec … and …` chain is split into the
  strongly connected components of `Il/Ast.lean`: {iter, typ, exp, expfield, path, iterexp, sym, arg} (mutual), then
  `eq_param`, `eq_prem`.
  Within each group the OCaml order and clause order are kept.
* OCaml matches on `e1.it, e2.it`; Lean matches on the phrase itself (`⟨it, _, _⟩`) so that well-founded recursion
  sees the structural decrease. Same semantics.
-/
import SpecTec.Il.Ast
import SpecTec.Backend.Lean.Util

namespace SpecTec.Il.Eq
open SpecTec.Xl
open SpecTec.Il.Ast

/-! ## Helpers -/

/-- OCaml: `eq_opt eq_x xo1 xo2`. The fallback `| _, _ -> xo1 = xo2` is reached only when at least one side is
`None`; there polymorphic `=` is `true` iff both are `None`. -/
def eq_opt {α β : Type} (eq_x : α → β → Bool) (xo1 : Option α) (xo2 : Option β) : Bool :=
  match xo1, xo2 with
  | some x1, some x2 => eq_x x1 x2
  | none, none => true
  | _, _ => false

/-- OCaml: `List.for_all2 p l1 l2` (stdlib), pure. OCaml raises `Invalid_argument "List.for_all2"` when the lists
have different lengths; that branch is unreachable from `eq_list` (guarded by the length test) and returns `false`
here. (no OCaml counterpart in eq.ml) -/
def for_all2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a1 :: l1, a2 :: l2 => p a1 a2 && for_all2 p l1 l2
  | _, _ => false

/-- OCaml: `eq_list eq_x xs1 xs2 = List.length xs1 = List.length xs2 && List.for_all2 eq_x xs1 xs2`. -/
def eq_list {α β : Type} (eq_x : α → β → Bool) (xs1 : List α) (xs2 : List β) : Bool :=
  xs1.length == xs2.length && for_all2 eq_x xs1 xs2

/-- OCaml: `eq_pair eq_x eq_y (x1, y1) (x2, y2)` (not exported by eq.mli). -/
def eq_pair {α β γ δ : Type} (eq_x : α → γ → Bool) (eq_y : β → δ → Bool) : α × β → γ × δ → Bool
  | (x1, y1), (x2, y2) => eq_x x1 x2 && eq_y y1 y2

/-! ### Well-founded recursion through the helpers (no OCaml counterpart)

`wf_preprocess` rules in the style of `List.map_wfParam` / `List.map_unattach`: a recursive call
`eq_list f xs1 xs2` inside a definition by well-founded recursion is rewritten to
`eq_list (fun ⟨x, h⟩ y => f x y) xs1.attach xs2`, which puts `h : x ∈ xs1` in the context of the recursive call;
`eq_pair` and `eq_opt` are unfolded (so that projections / pattern matching expose the decrease). These rules are
`scoped`: they are active in this namespace and wherever `SpecTec.Il.Eq` is opened. -/

theorem for_all2_map_left {α α' β : Type} (g : α' → α) (f : α → β → Bool) :
    ∀ (xs : List α') (ys : List β), for_all2 f (xs.map g) ys = for_all2 (fun x y => f (g x) y) xs ys
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [for_all2, for_all2_map_left g f xs ys]

theorem eq_list_map_left {α α' β : Type} (g : α' → α) (f : α → β → Bool) (xs : List α') (ys : List β) :
    eq_list f (xs.map g) ys = eq_list (fun x y => f (g x) y) xs ys := by
  simp [eq_list, for_all2_map_left]

@[scoped wf_preprocess] theorem eq_list_wfParam {α β : Type} {xs1 : List α} {xs2 : List β} {f : α → β → Bool} :
    eq_list f (wfParam xs1) xs2 = eq_list f xs1.attach.unattach xs2 := by
  simp [wfParam]

@[scoped wf_preprocess] theorem eq_list_unattach {α β : Type} {P : α → Prop} {xs1 : List (Subtype P)}
    {xs2 : List β} {f : α → β → Bool} :
    eq_list f xs1.unattach xs2 = eq_list (fun ⟨x, h⟩ y =>
      binderNameHint x f <| binderNameHint h () <| f (wfParam x) y) xs1 xs2 := by
  simp only [List.unattach, eq_list_map_left, wfParam, binderNameHint]

@[scoped wf_preprocess] theorem eq_pair_wf {α β γ δ : Type} (eq_x : α → γ → Bool) (eq_y : β → δ → Bool)
    (p1 : α × β) (p2 : γ × δ) : eq_pair eq_x eq_y p1 p2 = (eq_x p1.1 p2.1 && eq_y p1.2 p2.2) := by
  cases p1; cases p2; rfl

@[scoped wf_preprocess] theorem eq_opt_wf {α β : Type} (eq_x : α → β → Bool) (xo1 : Option α) (xo2 : Option β) :
    eq_opt eq_x xo1 xo2 =
      (match xo1, xo2 with
       | some x1, some x2 => eq_x x1 x2
       | none, none => true
       | _, _ => false) := rfl

/-! ## OCaml's polymorphic `=` on the IL AST (no OCaml counterpart)

`ocaml_eq_foo a b` is OCaml's `a = b` at type `foo`: every field compared, regions, notes and atom info included,
`Num` by `Xl.Num`'s `BEq` (IEEE `==` on reals: `nan <> nan`, `0.0 = -0.0`). It is the derived `BEq` of `Il/Ast.lean`
written as total structural recursion (the derived one is `partial`, hence opaque to proofs). Used only for the
fallbacks of `eq.ml`. -/

/-- OCaml's `=` on `'a Mixop.mixop`. -/
def ocaml_eq_mixop {α : Type} [BEq α] (m1 m2 : Mixop.Mixop α) : Bool :=
  match m1, m2 with
  | .Arg x1, .Arg x2 => x1 == x2
  | .Atom a1, .Atom a2 => a1 == a2
  | .Brack l1 m1 r1, .Brack l2 m2 r2 => l1 == l2 && ocaml_eq_mixop m1 m2 && r1 == r2
  | .Infix m11 a1 m12, .Infix m21 a2 m22 => ocaml_eq_mixop m11 m21 && a1 == a2 && ocaml_eq_mixop m12 m22
  | .Seq ms1, .Seq ms2 => eq_list ocaml_eq_mixop ms1 ms2
  | _, _ => false
termination_by sizeOf m1

mutual

def ocaml_eq_iter (iter1 iter2 : Iter) : Bool :=
  match iter1, iter2 with
  | .Opt, .Opt => true
  | .List, .List => true
  | .List1, .List1 => true
  | .ListN e1 xo1, .ListN e2 xo2 => ocaml_eq_exp e1 e2 && xo1 == xo2
  | _, _ => false
termination_by sizeOf iter1

def ocaml_eq_typ (t1 t2 : Typ) : Bool :=
  match t1, t2 with
  | ⟨it1, at1⟩, ⟨it2, at2⟩ => ocaml_eq_typ' it1 it2 && at1 == at2
termination_by sizeOf t1

def ocaml_eq_typ' (t1 t2 : Typ') : Bool :=
  match t1, t2 with
  | .VarT x1 as1, .VarT x2 as2 => x1 == x2 && eq_list ocaml_eq_arg as1 as2
  | .BoolT, .BoolT => true
  | .NumT nt1, .NumT nt2 => nt1 == nt2
  | .TextT, .TextT => true
  | .TupT xts1, .TupT xts2 => eq_list (eq_pair (· == ·) ocaml_eq_typ) xts1 xts2
  | .IterT t11 iter1, .IterT t21 iter2 => ocaml_eq_typ t11 t21 && ocaml_eq_iter iter1 iter2
  | _, _ => false
termination_by sizeOf t1

def ocaml_eq_exp (e1 e2 : Exp) : Bool :=
  match e1, e2 with
  | ⟨it1, at1, note1⟩, ⟨it2, at2, note2⟩ => ocaml_eq_exp' it1 it2 && at1 == at2 && ocaml_eq_typ note1 note2
termination_by sizeOf e1

def ocaml_eq_exp' (e1 e2 : Exp') : Bool :=
  match e1, e2 with
  | .VarE x1, .VarE x2 => x1 == x2
  | .BoolE b1, .BoolE b2 => b1 == b2
  | .NumE n1, .NumE n2 => n1 == n2
  | .TextE s1, .TextE s2 => s1 == s2
  | .UnE op1 ot1 e11, .UnE op2 ot2 e21 => op1 == op2 && ot1 == ot2 && ocaml_eq_exp e11 e21
  | .BinE op1 ot1 e11 e12, .BinE op2 ot2 e21 e22 =>
    op1 == op2 && ot1 == ot2 && ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .CmpE op1 ot1 e11 e12, .CmpE op2 ot2 e21 e22 =>
    op1 == op2 && ot1 == ot2 && ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .TupE es1, .TupE es2 => eq_list ocaml_eq_exp es1 es2
  | .ProjE e11 i1, .ProjE e21 i2 => ocaml_eq_exp e11 e21 && i1 == i2
  | .CaseE op1 e11 ch1, .CaseE op2 e21 ch2 => ocaml_eq_mixop op1 op2 && ocaml_eq_exp e11 e21 && ch1 == ch2
  | .UncaseE e11 op1, .UncaseE e21 op2 => ocaml_eq_exp e11 e21 && ocaml_eq_mixop op1 op2
  | .OptE eo1, .OptE eo2 => eq_opt ocaml_eq_exp eo1 eo2
  | .TheE e11, .TheE e21 => ocaml_eq_exp e11 e21
  | .StrE efs1 ch1, .StrE efs2 ch2 => eq_list (eq_pair (· == ·) ocaml_eq_exp) efs1 efs2 && ch1 == ch2
  | .DotE e11 atom1, .DotE e21 atom2 => ocaml_eq_exp e11 e21 && atom1 == atom2
  | .CompE e11 e12, .CompE e21 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .ListE es1, .ListE es2 => eq_list ocaml_eq_exp es1 es2
  | .LiftE e11, .LiftE e21 => ocaml_eq_exp e11 e21
  | .MemE e11 e12, .MemE e21 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .LenE e11, .LenE e21 => ocaml_eq_exp e11 e21
  | .CatE e11 e12, .CatE e21 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .IdxE e11 e12, .IdxE e21 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .SliceE e11 e12 e13, .SliceE e21 e22 e23 =>
    ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22 && ocaml_eq_exp e13 e23
  | .UpdE e11 p1 e12, .UpdE e21 p2 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_path p1 p2 && ocaml_eq_exp e12 e22
  | .ExtE e11 p1 e12, .ExtE e21 p2 e22 => ocaml_eq_exp e11 e21 && ocaml_eq_path p1 p2 && ocaml_eq_exp e12 e22
  | .IfE e11 e12 e13, .IfE e21 e22 e23 =>
    ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22 && ocaml_eq_exp e13 e23
  | .CallE x1 as1, .CallE x2 as2 => x1 == x2 && eq_list ocaml_eq_arg as1 as2
  | .IterE e11 iter1, .IterE e21 iter2 => ocaml_eq_exp e11 e21 && ocaml_eq_iterexp iter1 iter2
  | .CvtE e11 nt11 nt12, .CvtE e21 nt21 nt22 => ocaml_eq_exp e11 e21 && nt11 == nt21 && nt12 == nt22
  | .SubE e11 t11 t12, .SubE e21 t21 t22 => ocaml_eq_exp e11 e21 && ocaml_eq_typ t11 t21 && ocaml_eq_typ t12 t22
  | _, _ => false
termination_by sizeOf e1

def ocaml_eq_path (p1 p2 : Path) : Bool :=
  match p1, p2 with
  | ⟨it1, at1, note1⟩, ⟨it2, at2, note2⟩ => ocaml_eq_path' it1 it2 && at1 == at2 && ocaml_eq_typ note1 note2
termination_by sizeOf p1

def ocaml_eq_path' (p1 p2 : Path') : Bool :=
  match p1, p2 with
  | .RootP, .RootP => true
  | .IdxP p11 e1, .IdxP p21 e2 => ocaml_eq_path p11 p21 && ocaml_eq_exp e1 e2
  | .SliceP p11 e11 e12, .SliceP p21 e21 e22 => ocaml_eq_path p11 p21 && ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .DotP p11 atom1, .DotP p21 atom2 => ocaml_eq_path p11 p21 && atom1 == atom2
  | _, _ => false
termination_by sizeOf p1

def ocaml_eq_iterexp (ie1 ie2 : Iterexp) : Bool :=
  match ie1, ie2 with
  | (iter1, xes1), (iter2, xes2) => ocaml_eq_iter iter1 iter2 && eq_list (eq_pair (· == ·) ocaml_eq_exp) xes1 xes2
termination_by sizeOf ie1

def ocaml_eq_sym (g1 g2 : Sym) : Bool :=
  match g1, g2 with
  | ⟨it1, at1⟩, ⟨it2, at2⟩ => ocaml_eq_sym' it1 it2 && at1 == at2
termination_by sizeOf g1

def ocaml_eq_sym' (g1 g2 : Sym') : Bool :=
  match g1, g2 with
  | .VarG x1 args1, .VarG x2 args2 => x1 == x2 && eq_list ocaml_eq_arg args1 args2
  | .NumG n1, .NumG n2 => n1 == n2
  | .TextG s1, .TextG s2 => s1 == s2
  | .EpsG, .EpsG => true
  | .SeqG gs1, .SeqG gs2 => eq_list ocaml_eq_sym gs1 gs2
  | .AltG gs1, .AltG gs2 => eq_list ocaml_eq_sym gs1 gs2
  | .RangeG g11 g12, .RangeG g21 g22 => ocaml_eq_sym g11 g21 && ocaml_eq_sym g12 g22
  | .IterG g11 iter1, .IterG g21 iter2 => ocaml_eq_sym g11 g21 && ocaml_eq_iterexp iter1 iter2
  | .AttrG e1 g11, .AttrG e2 g21 => ocaml_eq_exp e1 e2 && ocaml_eq_sym g11 g21
  | _, _ => false
termination_by sizeOf g1

def ocaml_eq_arg (a1 a2 : Arg) : Bool :=
  match a1, a2 with
  | ⟨it1, at1⟩, ⟨it2, at2⟩ => ocaml_eq_arg' it1 it2 && at1 == at2
termination_by sizeOf a1

def ocaml_eq_arg' (a1 a2 : Arg') : Bool :=
  match a1, a2 with
  | .ExpA e1, .ExpA e2 => ocaml_eq_exp e1 e2
  | .TypA t1, .TypA t2 => ocaml_eq_typ t1 t2
  | .DefA x1, .DefA x2 => x1 == x2
  | .GramA g1, .GramA g2 => ocaml_eq_sym g1 g2
  | _, _ => false
termination_by sizeOf a1

end

mutual

def ocaml_eq_param (p1 p2 : Param) : Bool :=
  match p1, p2 with
  | ⟨it1, at1⟩, ⟨it2, at2⟩ => ocaml_eq_param' it1 it2 && at1 == at2
termination_by sizeOf p1

def ocaml_eq_param' (p1 p2 : Param') : Bool :=
  match p1, p2 with
  | .ExpP x1 t1, .ExpP x2 t2 => x1 == x2 && ocaml_eq_typ t1 t2
  | .TypP x1, .TypP x2 => x1 == x2
  | .DefP x1 ps1 t1, .DefP x2 ps2 t2 => x1 == x2 && eq_list ocaml_eq_param ps1 ps2 && ocaml_eq_typ t1 t2
  | .GramP x1 ps1 t1, .GramP x2 ps2 t2 => x1 == x2 && eq_list ocaml_eq_param ps1 ps2 && ocaml_eq_typ t1 t2
  | _, _ => false
termination_by sizeOf p1

end

mutual

def ocaml_eq_prem (prem1 prem2 : Prem) : Bool :=
  match prem1, prem2 with
  | ⟨it1, at1⟩, ⟨it2, at2⟩ => ocaml_eq_prem' it1 it2 && at1 == at2
termination_by sizeOf prem1

def ocaml_eq_prem' (prem1 prem2 : Prem') : Bool :=
  match prem1, prem2 with
  | .RulePr x1 as1 op1 e1, .RulePr x2 as2 op2 e2 =>
    x1 == x2 && eq_list ocaml_eq_arg as1 as2 && ocaml_eq_mixop op1 op2 && ocaml_eq_exp e1 e2
  | .IfPr e1, .IfPr e2 => ocaml_eq_exp e1 e2
  | .LetPr qs1 e11 e12, .LetPr qs2 e21 e22 =>
    eq_list ocaml_eq_param qs1 qs2 && ocaml_eq_exp e11 e21 && ocaml_eq_exp e12 e22
  | .ElsePr, .ElsePr => true
  | .IterPr pr1 ie1, .IterPr pr2 ie2 => ocaml_eq_prem pr1 pr2 && ocaml_eq_iterexp ie1 ie2
  | .NegPr pr1, .NegPr pr2 => ocaml_eq_prem pr1 pr2
  | _, _ => false
termination_by sizeOf prem1

end

/-! ## Ids -/

def eq_id (x1 x2 : Ident) : Bool :=
  x1.it == x2.it

def eq_atom (atom1 atom2 : Atom) : Bool :=
  Atom.eq atom1 atom2

def eq_mixop (op1 op2 : Mixop) : Bool :=
  Mixop.eq op1 op2

mutual

-- ## Iteration

def eq_iter (iter1 iter2 : Iter) : Bool :=
  match iter1, iter2 with
  | .ListN e1 xo1, .ListN e2 xo2 => eq_exp e1 e2 && eq_opt eq_id xo1 xo2
  | _, _ => ocaml_eq_iter iter1 iter2
termination_by sizeOf iter1

-- ## Types

def eq_typ (t1 t2 : Typ) : Bool :=
  match t1, t2 with
  | ⟨.VarT x1 as1, _⟩, ⟨.VarT x2 as2, _⟩ => eq_id x1 x2 && eq_list eq_arg as1 as2
  | ⟨.TupT xts1, _⟩, ⟨.TupT xts2, _⟩ => eq_list (eq_pair eq_id eq_typ) xts1 xts2
  | ⟨.IterT t11 iter1, _⟩, ⟨.IterT t21 iter2, _⟩ =>
    eq_typ t11 t21 && eq_iter iter1 iter2
  | _, _ => ocaml_eq_typ' t1.it t2.it
termination_by sizeOf t1

-- ## Expressions

def eq_exp (e1 e2 : Exp) : Bool :=
  match e1, e2 with
  | ⟨.VarE x1, _, _⟩, ⟨.VarE x2, _, _⟩ => eq_id x1 x2
  | ⟨.UnE op1 ot1 e11, _, _⟩, ⟨.UnE op2 ot2 e21, _, _⟩ =>
    op1 == op2 && ot1 == ot2 && eq_exp e11 e21
  | ⟨.BinE op1 ot1 e11 e12, _, _⟩, ⟨.BinE op2 ot2 e21 e22, _, _⟩ =>
    op1 == op2 && ot1 == ot2 && eq_exp e11 e21 && eq_exp e12 e22
  | ⟨.CmpE op1 ot1 e11 e12, _, _⟩, ⟨.CmpE op2 ot2 e21 e22, _, _⟩ =>
    op1 == op2 && ot1 == ot2 && eq_exp e11 e21 && eq_exp e12 e22
  | ⟨.LiftE e11, _, _⟩, ⟨.LiftE e21, _, _⟩
  | ⟨.LenE e11, _, _⟩, ⟨.LenE e21, _, _⟩ => eq_exp e11 e21
  | ⟨.IdxE e11 e12, _, _⟩, ⟨.IdxE e21 e22, _, _⟩
  | ⟨.CompE e11 e12, _, _⟩, ⟨.CompE e21 e22, _, _⟩
  | ⟨.MemE e11 e12, _, _⟩, ⟨.MemE e21 e22, _, _⟩
  | ⟨.CatE e11 e12, _, _⟩, ⟨.CatE e21 e22, _, _⟩ => eq_exp e11 e21 && eq_exp e12 e22
  | ⟨.SliceE e11 e12 e13, _, _⟩, ⟨.SliceE e21 e22 e23, _, _⟩ =>
    eq_exp e11 e21 && eq_exp e12 e22 && eq_exp e13 e23
  | ⟨.UpdE e11 p1 e12, _, _⟩, ⟨.UpdE e21 p2 e22, _, _⟩
  | ⟨.ExtE e11 p1 e12, _, _⟩, ⟨.ExtE e21 p2 e22, _, _⟩ =>
    eq_exp e11 e21 && eq_path p1 p2 && eq_exp e12 e22
  | ⟨.TupE es1, _, _⟩, ⟨.TupE es2, _, _⟩
  | ⟨.ListE es1, _, _⟩, ⟨.ListE es2, _, _⟩ => eq_list eq_exp es1 es2
  | ⟨.StrE efs1 ch1, _, _⟩, ⟨.StrE efs2 ch2, _, _⟩ =>
    eq_list eq_expfield efs1 efs2 && ch1 == ch2
  | ⟨.DotE e11 atom1, _, _⟩, ⟨.DotE e21 atom2, _, _⟩ =>
    eq_exp e11 e21 && eq_atom atom1 atom2
  | ⟨.UncaseE e1 op1, _, _⟩, ⟨.UncaseE e2 op2, _, _⟩ =>
    eq_mixop op1 op2 && eq_exp e1 e2
  | ⟨.CallE x1 as1, _, _⟩, ⟨.CallE x2 as2, _, _⟩ => eq_id x1 x2 && eq_list eq_arg as1 as2
  | ⟨.IterE e11 iter1, _, _⟩, ⟨.IterE e21 iter2, _, _⟩ =>
    eq_exp e11 e21 && eq_iterexp iter1 iter2
  | ⟨.OptE eo1, _, _⟩, ⟨.OptE eo2, _, _⟩ => eq_opt eq_exp eo1 eo2
  | ⟨.ProjE e1 i1, _, _⟩, ⟨.ProjE e2 i2, _, _⟩ => eq_exp e1 e2 && i1 == i2
  | ⟨.TheE e1, _, _⟩, ⟨.TheE e2, _, _⟩ => eq_exp e1 e2
  | ⟨.CaseE op1 e1 ch1, _, _⟩, ⟨.CaseE op2 e2 ch2, _, _⟩ =>
    eq_mixop op1 op2 && eq_exp e1 e2 && ch1 == ch2
  | ⟨.CvtE e1 nt11 nt12, _, _⟩, ⟨.CvtE e2 nt21 nt22, _, _⟩ =>
    eq_exp e1 e2 && nt11 == nt21 && nt12 == nt22
  | ⟨.SubE e1 t11 t12, _, _⟩, ⟨.SubE e2 t21 t22, _, _⟩ =>
    eq_exp e1 e2 && eq_typ t11 t21 && eq_typ t12 t22
  | _, _ => ocaml_eq_exp' e1.it e2.it
termination_by sizeOf e1

def eq_expfield (ef1 ef2 : Expfield) : Bool :=
  match ef1, ef2 with
  | (atom1, e1), (atom2, e2) => eq_atom atom1 atom2 && eq_exp e1 e2
termination_by sizeOf ef1

def eq_path (p1 p2 : Path) : Bool :=
  match p1, p2 with
  | ⟨.RootP, _, _⟩, ⟨.RootP, _, _⟩ => true
  | ⟨.IdxP p11 e1, _, _⟩, ⟨.IdxP p21 e2, _, _⟩ => eq_path p11 p21 && eq_exp e1 e2
  | ⟨.SliceP p11 e11 e12, _, _⟩, ⟨.SliceP p21 e21 e22, _, _⟩ =>
    eq_path p11 p21 && eq_exp e11 e21 && eq_exp e12 e22
  | ⟨.DotP p11 atom1, _, _⟩, ⟨.DotP p21 atom2, _, _⟩ =>
    eq_path p11 p21 && eq_atom atom1 atom2
  | _, _ => ocaml_eq_path' p1.it p2.it
termination_by sizeOf p1

def eq_iterexp (ie1 ie2 : Iterexp) : Bool :=
  match ie1, ie2 with
  | (iter1, xes1), (iter2, xes2) => eq_iter iter1 iter2 && eq_list (eq_pair eq_id eq_exp) xes1 xes2
termination_by sizeOf ie1

-- ## Grammars

def eq_sym (g1 g2 : Sym) : Bool :=
  match g1, g2 with
  | ⟨.VarG x1 args1, _⟩, ⟨.VarG x2 args2, _⟩ =>
    eq_id x1 x2 && eq_list eq_arg args1 args2
  | ⟨.SeqG gs1, _⟩, ⟨.SeqG gs2, _⟩
  | ⟨.AltG gs1, _⟩, ⟨.AltG gs2, _⟩ => eq_list eq_sym gs1 gs2
  | ⟨.RangeG g11 g12, _⟩, ⟨.RangeG g21 g22, _⟩ => eq_sym g11 g21 && eq_sym g12 g22
  | ⟨.IterG g11 iter1, _⟩, ⟨.IterG g21 iter2, _⟩ =>
    eq_sym g11 g21 && eq_iterexp iter1 iter2
  | ⟨.AttrG e1 g11, _⟩, ⟨.AttrG e2 g21, _⟩ => eq_exp e1 e2 && eq_sym g11 g21
  | _, _ => ocaml_eq_sym' g1.it g2.it
termination_by sizeOf g1

-- ## Definitions (arguments; parameters are below, outside the knot)

def eq_arg (a1 a2 : Arg) : Bool :=
  match a1, a2 with
  | ⟨.ExpA e1, _⟩, ⟨.ExpA e2, _⟩ => eq_exp e1 e2
  | ⟨.TypA t1, _⟩, ⟨.TypA t2, _⟩ => eq_typ t1 t2
  | ⟨.DefA x1, _⟩, ⟨.DefA x2, _⟩ => eq_id x1 x2
  | ⟨.GramA g1, _⟩, ⟨.GramA g2, _⟩ => eq_sym g1 g2
  | _, _ => false
termination_by sizeOf a1

end

def eq_param (p1 p2 : Param) : Bool :=
  match p1, p2 with
  | ⟨.ExpP x1 t1, _⟩, ⟨.ExpP x2 t2, _⟩ => eq_id x1 x2 && eq_typ t1 t2
  | ⟨.TypP x1, _⟩, ⟨.TypP x2, _⟩ => eq_id x1 x2
  | ⟨.DefP x1 ps1 t1, _⟩, ⟨.DefP x2 ps2 t2, _⟩ =>
    eq_id x1 x2 && eq_list eq_param ps1 ps2 && eq_typ t1 t2
  | ⟨.GramP x1 ps1 t1, _⟩, ⟨.GramP x2 ps2 t2, _⟩ =>
    eq_id x1 x2 && eq_list eq_param ps1 ps2 && eq_typ t1 t2
  | _, _ => false
termination_by sizeOf p1

/-! ## Premises -/

def eq_prem (prem1 prem2 : Prem) : Bool :=
  match prem1, prem2 with
  | ⟨.RulePr x1 as1 op1 e1, _⟩, ⟨.RulePr x2 as2 op2 e2, _⟩ =>
    eq_id x1 x2 && eq_list eq_arg as1 as2 && eq_mixop op1 op2 && eq_exp e1 e2
  | ⟨.IfPr e1, _⟩, ⟨.IfPr e2, _⟩ => eq_exp e1 e2
  | ⟨.IterPr prem1 e1, _⟩, ⟨.IterPr prem2 e2, _⟩ =>
    eq_prem prem1 prem2 && eq_iterexp e1 e2
  | ⟨.LetPr qs1 e11 e12, _⟩, ⟨.LetPr qs2 e21 e22, _⟩ =>
    eq_list eq_param qs1 qs2 && eq_exp e11 e21 && eq_exp e12 e22
  | _, _ => ocaml_eq_prem' prem1.it prem2.it
termination_by sizeOf prem1

end SpecTec.Il.Eq
