/-
Port of `spectec/src/il/eq.ml` / `eq.mli`: syntactic equality on the IL modulo regions, type notes and hints.

Every OCaml definition is ported (same names, same clause order, same fallbacks); sanity lemmas below. The Lean
backend uses `eq_list`, `eq_arg`, `eq_prem` and `eq_exp` (`remove_overlapping_clauses`).

What `Il.Eq` compares:
* identifiers by their string, atoms by `Atom.eq` (ignores region and info), mixops by `Mixop.eq` (compares the
  flattened atom groups, ignores the tree shape);
* everything else constructor by constructor, ignoring regions and the type notes of expressions and paths, and the
  hints of type fields / cases;
* EXCEPT where `eq.ml` falls back to OCaml's polymorphic `=` (`| _, _ -> e1.it = e2.it` & co.). The fallback is
  reached for leaf constructors (fine) and for constructors that have no explicit case, which then are compared
  WITH regions, notes and atom info: `IfE` (eq.ml:107) and `NegPr` (eq.ml:152). This is reproduced exactly.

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
  it is guarded by the length test, so the raising branch is unreachable (lemma `for_all2_eq_Lst_for_all2`).
* Order of definitions: Lean needs declaration before use, so the OCaml `let rec … and …` chain is split into the
  strongly connected components of `Il/Ast.lean`: {iter, typ, exp, expfield, path, iterexp, sym, arg} (mutual), then
  `eq_param`, `eq_prem`, and finally `eq_typfield`, `eq_typcase`, `eq_deftyp` (in OCaml `eq_deftyp` comes first).
  Within each group the OCaml order and clause order are kept.
* OCaml matches on `e1.it, e2.it`; Lean matches on the phrase itself (`⟨it, _, _⟩`) so that well-founded recursion
  sees the structural decrease. Same semantics.
-/
import SpecTec.Il.AstBEq
import SpecTec.Util.OCaml

namespace SpecTec.Il.Eq
open SpecTec.Util.Source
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

-- `eq_deftyp`, `eq_typfield`, `eq_typcase`: after `eq_prem` below (they are not part of this recursive knot).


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


/-! ## Types, continued (OCaml: right after `eq_typ`) -/

def eq_typfield (tf1 tf2 : Typfield) : Bool :=
  match tf1, tf2 with
  | (atom1, (t1, qs1, prems1), _), (atom2, (t2, qs2, prems2), _) =>
    eq_atom atom1 atom2 && eq_typ t1 t2 &&
    eq_list eq_param qs1 qs2 && eq_list eq_prem prems1 prems2

def eq_typcase (tc1 tc2 : Typcase) : Bool :=
  match tc1, tc2 with
  | (op1, (t1, qs1, prems1), _), (op2, (t2, qs2, prems2), _) =>
    eq_mixop op1 op2 && eq_typ t1 t2 &&
    eq_list eq_param qs1 qs2 && eq_list eq_prem prems1 prems2

def eq_deftyp (dt1 dt2 : Deftyp) : Bool :=
  match dt1.it, dt2.it with
  | .AliasT t1, .AliasT t2 => eq_typ t1 t2
  | .StructT tfs1, .StructT tfs2 => eq_list eq_typfield tfs1 tfs2
  | .VariantT tcs1, .VariantT tcs2 => eq_list eq_typcase tcs1 tcs2
  | _, _ => false


/-! ## NaN-freedom (no OCaml counterpart)

`nan_free_foo x` holds iff no `NumE (Real r)` literal anywhere in `x` (notes included) is a NaN. It is the side
condition of the reflexivity lemmas: OCaml's `=` is IEEE on floats (`nan <> nan`), and the fallbacks of `eq.ml`
inherit this (`eq_exp (NumE nan) (NumE nan) = false`, see `eq_exp_nan` below). Hints (`HintExp`) are not
inspected: `Il.Eq` ignores them. -/

def nan_free_num : Num → Bool
  | .Real r => !r.isNaN
  | _ => true

mutual

def nan_free_iter (iter : Iter) : Bool :=
  match iter with
  | .Opt => true
  | .List => true
  | .List1 => true
  | .ListN e _ => nan_free_exp e
termination_by sizeOf iter

def nan_free_typ (t : Typ) : Bool :=
  match t with
  | ⟨it, _⟩ => nan_free_typ' it
termination_by sizeOf t

def nan_free_typ' (t : Typ') : Bool :=
  match t with
  | .VarT _ as_ => as_.all nan_free_arg
  | .BoolT => true
  | .NumT _ => true
  | .TextT => true
  | .TupT xts => xts.all (fun xt => nan_free_typ xt.2)
  | .IterT t1 iter => nan_free_typ t1 && nan_free_iter iter
termination_by sizeOf t

def nan_free_exp (e : Exp) : Bool :=
  match e with
  | ⟨it, _, note⟩ => nan_free_exp' it && nan_free_typ note
termination_by sizeOf e

def nan_free_exp' (e : Exp') : Bool :=
  match e with
  | .VarE _ => true
  | .BoolE _ => true
  | .NumE n => nan_free_num n
  | .TextE _ => true
  | .UnE _ _ e1 => nan_free_exp e1
  | .BinE _ _ e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .CmpE _ _ e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .TupE es => es.all nan_free_exp
  | .ProjE e1 _ => nan_free_exp e1
  | .CaseE _ e1 _ => nan_free_exp e1
  | .UncaseE e1 _ => nan_free_exp e1
  | .OptE eo => match eo with
    | none => true
    | some e1 => nan_free_exp e1
  | .TheE e1 => nan_free_exp e1
  | .StrE efs _ => efs.all (fun ef => nan_free_exp ef.2)
  | .DotE e1 _ => nan_free_exp e1
  | .CompE e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .ListE es => es.all nan_free_exp
  | .LiftE e1 => nan_free_exp e1
  | .MemE e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .LenE e1 => nan_free_exp e1
  | .CatE e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .IdxE e1 e2 => nan_free_exp e1 && nan_free_exp e2
  | .SliceE e1 e2 e3 => nan_free_exp e1 && nan_free_exp e2 && nan_free_exp e3
  | .UpdE e1 p e2 => nan_free_exp e1 && nan_free_path p && nan_free_exp e2
  | .ExtE e1 p e2 => nan_free_exp e1 && nan_free_path p && nan_free_exp e2
  | .IfE e1 e2 e3 => nan_free_exp e1 && nan_free_exp e2 && nan_free_exp e3
  | .CallE _ as_ => as_.all nan_free_arg
  | .IterE e1 ie => nan_free_exp e1 && nan_free_iterexp ie
  | .CvtE e1 _ _ => nan_free_exp e1
  | .SubE e1 t1 t2 => nan_free_exp e1 && nan_free_typ t1 && nan_free_typ t2
termination_by sizeOf e

def nan_free_path (p : Path) : Bool :=
  match p with
  | ⟨it, _, note⟩ => nan_free_path' it && nan_free_typ note
termination_by sizeOf p

def nan_free_path' (p : Path') : Bool :=
  match p with
  | .RootP => true
  | .IdxP p1 e1 => nan_free_path p1 && nan_free_exp e1
  | .SliceP p1 e1 e2 => nan_free_path p1 && nan_free_exp e1 && nan_free_exp e2
  | .DotP p1 _ => nan_free_path p1
termination_by sizeOf p

def nan_free_iterexp (ie : Iterexp) : Bool :=
  match ie with
  | (iter, xes) => nan_free_iter iter && xes.all (fun xe => nan_free_exp xe.2)
termination_by sizeOf ie

def nan_free_sym (g : Sym) : Bool :=
  match g with
  | ⟨it, _⟩ => nan_free_sym' it
termination_by sizeOf g

def nan_free_sym' (g : Sym') : Bool :=
  match g with
  | .VarG _ args => args.all nan_free_arg
  | .NumG _ => true
  | .TextG _ => true
  | .EpsG => true
  | .SeqG gs => gs.all nan_free_sym
  | .AltG gs => gs.all nan_free_sym
  | .RangeG g1 g2 => nan_free_sym g1 && nan_free_sym g2
  | .IterG g1 ie => nan_free_sym g1 && nan_free_iterexp ie
  | .AttrG e1 g1 => nan_free_exp e1 && nan_free_sym g1
termination_by sizeOf g

def nan_free_arg (a : Arg) : Bool :=
  match a with
  | ⟨it, _⟩ => nan_free_arg' it
termination_by sizeOf a

def nan_free_arg' (a : Arg') : Bool :=
  match a with
  | .ExpA e => nan_free_exp e
  | .TypA t => nan_free_typ t
  | .DefA _ => true
  | .GramA g => nan_free_sym g
termination_by sizeOf a

end

mutual

def nan_free_param (p : Param) : Bool :=
  match p with
  | ⟨it, _⟩ => nan_free_param' it
termination_by sizeOf p

def nan_free_param' (p : Param') : Bool :=
  match p with
  | .ExpP _ t => nan_free_typ t
  | .TypP _ => true
  | .DefP _ ps t => ps.all nan_free_param && nan_free_typ t
  | .GramP _ ps t => ps.all nan_free_param && nan_free_typ t
termination_by sizeOf p

end

mutual

def nan_free_prem (prem : Prem) : Bool :=
  match prem with
  | ⟨it, _⟩ => nan_free_prem' it
termination_by sizeOf prem

def nan_free_prem' (prem : Prem') : Bool :=
  match prem with
  | .RulePr _ as_ _ e => as_.all nan_free_arg && nan_free_exp e
  | .IfPr e => nan_free_exp e
  | .LetPr qs e1 e2 => qs.all nan_free_param && nan_free_exp e1 && nan_free_exp e2
  | .ElsePr => true
  | .IterPr pr ie => nan_free_prem pr && nan_free_iterexp ie
  | .NegPr pr => nan_free_prem pr
termination_by sizeOf prem

end

/-- Hints are not inspected (`eq_typfield` ignores them). -/
def nan_free_typfield (tf : Typfield) : Bool :=
  match tf with
  | (_, (t, qs, prems), _) => nan_free_typ t && qs.all nan_free_param && prems.all nan_free_prem

def nan_free_typcase (tc : Typcase) : Bool :=
  match tc with
  | (_, (t, qs, prems), _) => nan_free_typ t && qs.all nan_free_param && prems.all nan_free_prem

def nan_free_deftyp (dt : Deftyp) : Bool :=
  match dt.it with
  | .AliasT t => nan_free_typ t
  | .StructT tfs => tfs.all nan_free_typfield
  | .VariantT tcs => tcs.all nan_free_typcase


/-! ## Sanity lemmas -/

section Lemmas
variable {α β : Type}

/-! ### Floats and numbers (IEEE `==`, via Lean's executable model of `Float`) -/

theorem float_beq_self (r : Float) : (r == r) = !r.isNaN := by
  show Float.beq r r = !(Float.isNaN r)
  simp only [Float.beq, Float.isNaN]
  show r.toModel.beq r.toModel = !r.toModel.isNaN
  simp only [Float.Model.beq, Float.Model.isNaN]
  generalize r.toModel.unpack = u
  cases u with
  | notANumber => rfl
  | infinity s => cases s <;> rfl
  | zero s => cases s <;> rfl
  | finite s m e h =>
    cases s <;> simp [Float.Model.UnpackedFloat.beq, Float.Model.UnpackedFloat.compare,
      Float.Model.UnpackedFloat.isNaN]

theorem unpacked_float_beq_comm (u v : Float.Model.UnpackedFloat) : u.beq v = v.beq u := by
  open Float.Model in
  cases u with
  | notANumber => cases v <;> rfl
  | infinity s => cases v <;> cases s <;> (try rename_i s'; cases s') <;> rfl
  | zero s =>
    cases v with
    | finite s' m e h => cases s <;> cases s' <;> rfl
    | _ => cases s <;> (try rename_i s'; cases s') <;> rfl
  | finite s m e h =>
    cases v with
    | finite s' m' e' h' =>
      cases s <;> cases s' <;> simp only [UnpackedFloat.beq, UnpackedFloat.compare] <;>
        (try rfl) <;> rw [Bool.eq_iff_iff] <;>
        simp only [beq_iff_eq, Option.some.injEq, Ordering.swap_eq_eq, Ordering.then_eq_eq,
          Std.LawfulEqOrd.compare_eq_iff_eq] <;>
        exact ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    | _ => cases s <;> (try rename_i s'; cases s') <;> rfl

theorem float_beq_comm (a b : Float) : (a == b) = (b == a) := by
  show Float.beq a b = Float.beq b a
  simp only [Float.beq]
  show a.toModel.beq b.toModel = b.toModel.beq a.toModel
  simp only [Float.Model.beq]
  exact unpacked_float_beq_comm _ _

/-- OCaml `nan <> nan` and `0.0 = -0.0` (IEEE equality, not Lean's `=` on `Float`). -/
example : (Float.nan == Float.nan) = false := by decide
example : ((0.0 : Float) == -0.0) = true := by decide

theorem num_beq_self (n : Num) : (n == n) = nan_free_num n := by
  cases n <;> simp [BEq.beq, nan_free_num] <;> exact float_beq_self _

theorem num_beq_comm (n1 n2 : Num) : (n1 == n2) = (n2 == n1) := by
  cases n1 <;> cases n2 <;> simp only [BEq.beq] <;> first | rfl | exact float_beq_comm _ _ | simp [eq_comm]

/-! ### `for_all2`, `eq_list`, `eq_opt`, `eq_pair` -/

/-- The pure `for_all2` agrees with the raising `Util.OCaml.Lst.for_all2` on lists of equal length (the only way
`eq_list` calls it). -/
theorem for_all2_eq_Lst_for_all2 (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length →
      (SpecTec.Util.OCaml.Lst.for_all2 p xs ys : SpecTec.Util.Error.Result Bool) = .ok (for_all2 p xs ys)
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have ih := for_all2_eq_Lst_for_all2 p xs ys (by simpa using h)
    simp only [SpecTec.Util.OCaml.Lst.for_all2, SpecTec.Util.OCaml.Lst.for_all2M] at ih ⊢
    cases hp : p x y <;> simp [for_all2, hp, ih] <;> rfl

theorem for_all2_iff (f : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      for_all2 f xs ys = true ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, f p.1 p.2 = true
  | [], [] => by simp [for_all2]
  | [], _ :: _ => by simp [for_all2]
  | _ :: _, [] => by simp [for_all2]
  | x :: xs, y :: ys => by
    simp only [for_all2, Bool.and_eq_true, for_all2_iff f xs ys, List.length_cons, List.zip_cons_cons,
      List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
    constructor
    · intro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
    · intro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩

/-- `eq_list` is "same length and pointwise related". -/
theorem eq_list_iff (f : α → β → Bool) (xs : List α) (ys : List β) :
    eq_list f xs ys = true ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, f p.1 p.2 = true := by
  simp only [eq_list, Bool.and_eq_true, beq_iff_eq, for_all2_iff]
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h; exact ⟨h.1, h⟩

theorem for_all2_imp {f g : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, f x y = true → g x y = true) →
      for_all2 f xs ys = true → for_all2 g xs ys = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [for_all2] at h
  | _ :: _, [], _, h => by simp [for_all2] at h
  | x :: xs, y :: ys, hfg, h => by
    simp only [for_all2, Bool.and_eq_true] at h ⊢
    exact ⟨hfg x (by simp) y h.1, for_all2_imp (fun x' hx' => hfg x' (by simp [hx'])) h.2⟩

theorem for_all2_swap {f : α → β → Bool} {g : β → α → Bool} :
    ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, f x y = true → g y x = true) →
      for_all2 f xs ys = true → for_all2 g ys xs = true
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [for_all2] at h
  | _ :: _, [], _, h => by simp [for_all2] at h
  | x :: xs, y :: ys, hfg, h => by
    simp only [for_all2, Bool.and_eq_true] at h ⊢
    exact ⟨hfg x (by simp) y h.1, for_all2_swap (fun x' hx' => hfg x' (by simp [hx'])) h.2⟩

theorem for_all2_refl {f : α → α → Bool} : ∀ {xs : List α}, (∀ x ∈ xs, f x x = true) → for_all2 f xs xs = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [for_all2, Bool.and_eq_true]
    exact ⟨h x (by simp), for_all2_refl (fun x' hx' => h x' (by simp [hx']))⟩

theorem eq_list_imp {f g : α → β → Bool} {xs : List α} {ys : List β}
    (hfg : ∀ x ∈ xs, ∀ y, f x y = true → g x y = true) : eq_list f xs ys = true → eq_list g xs ys = true := by
  simp only [eq_list, Bool.and_eq_true]
  exact fun ⟨hl, h⟩ => ⟨hl, for_all2_imp hfg h⟩

theorem eq_list_swap {f : α → β → Bool} {g : β → α → Bool} {xs : List α} {ys : List β}
    (hfg : ∀ x ∈ xs, ∀ y, f x y = true → g y x = true) : eq_list f xs ys = true → eq_list g ys xs = true := by
  simp only [eq_list, Bool.and_eq_true, beq_iff_eq]
  exact fun ⟨hl, h⟩ => ⟨hl.symm, for_all2_swap hfg h⟩

theorem eq_list_refl {f : α → α → Bool} {xs : List α} (h : ∀ x ∈ xs, f x x = true) : eq_list f xs xs = true := by
  simp only [eq_list, Bool.and_eq_true, beq_self_eq_true, true_and]
  exact for_all2_refl h

theorem eq_list_symm {f : α → α → Bool} {xs ys : List α}
    (hf : ∀ x ∈ xs, ∀ y, f x y = true → f y x = true) : eq_list f xs ys = true → eq_list f ys xs = true :=
  eq_list_swap hf

theorem eq_opt_imp {f g : α → β → Bool} {xo : Option α} {yo : Option β}
    (hfg : ∀ x, xo = some x → ∀ y, f x y = true → g x y = true) :
    eq_opt f xo yo = true → eq_opt g xo yo = true := by
  cases xo <;> cases yo <;> simp only [eq_opt] <;> first | exact id | exact hfg _ rfl _

theorem eq_opt_swap {f : α → β → Bool} {g : β → α → Bool} {xo : Option α} {yo : Option β}
    (hfg : ∀ x, xo = some x → ∀ y, f x y = true → g y x = true) :
    eq_opt f xo yo = true → eq_opt g yo xo = true := by
  cases xo <;> cases yo <;> simp only [eq_opt] <;> first | exact id | exact hfg _ rfl _

theorem eq_opt_refl {f : α → α → Bool} {xo : Option α} (h : ∀ x, xo = some x → f x x = true) :
    eq_opt f xo xo = true := by
  cases xo <;> simp only [eq_opt] <;> exact h _ rfl

theorem eq_opt_some_some (f : α → β → Bool) (x : α) (y : β) : eq_opt f (some x) (some y) = f x y := rfl
theorem eq_opt_none_none (f : α → β → Bool) : eq_opt f none none = true := rfl
theorem eq_opt_none_some (f : α → β → Bool) (y : β) : eq_opt f none (some y) = false := rfl
theorem eq_opt_some_none (f : α → β → Bool) (x : α) : eq_opt f (some x) none = false := rfl

/-! ### Mixops and atoms -/

theorem eq_list_iff_eq {f : α → α → Bool} :
    ∀ {xs ys : List α}, (∀ x ∈ xs, ∀ y, f x y = true ↔ x = y) → (eq_list f xs ys = true ↔ xs = ys)
  | [], [], _ => by simp [eq_list, for_all2]
  | [], _ :: _, _ => by simp [eq_list, for_all2]
  | _ :: _, [], _ => by simp [eq_list, for_all2]
  | x :: xs, y :: ys, h => by
    have ih := eq_list_iff_eq (xs := xs) (ys := ys) (fun x' hx' => h x' (by simp [hx']))
    simp only [eq_list, for_all2, Bool.and_eq_true, beq_iff_eq, List.length_cons, Nat.add_right_cancel_iff,
      List.cons.injEq] at ih ⊢
    rw [h x (by simp) y, ← ih]
    constructor
    · intro ⟨hl, hxy, hr⟩; exact ⟨hxy, hl, hr⟩
    · intro ⟨hxy, hl, hr⟩; exact ⟨hl, hxy, hr⟩

/-- OCaml's `=` on mixops is Lean's `=` (when the payload's `==` is lawful, e.g. `unit`). -/
theorem ocaml_eq_mixop_iff {α : Type} [BEq α] [LawfulBEq α] (m1 m2 : Mixop.Mixop α) :
    ocaml_eq_mixop m1 m2 = true ↔ m1 = m2 := by
  induction m1, m2 using ocaml_eq_mixop.induct with
  | case1 x1 x2 => simp [ocaml_eq_mixop]
  | case2 a1 a2 => simp [ocaml_eq_mixop]
  | case3 l1 m1 r1 l2 m2 r2 ih => simp [ocaml_eq_mixop, ih, and_assoc]
  | case4 m11 a1 m12 m21 a2 m22 ih1 ih2 => simp [ocaml_eq_mixop, ih1, ih2, and_assoc]
  | case5 ms1 ms2 ih =>
    simp only [ocaml_eq_mixop, Mixop.Mixop.Seq.injEq]
    exact eq_list_iff_eq (fun x hx y => ih y x hx)
  | case6 m1 m2 h1 h2 h3 h4 h5 =>
    rw [ocaml_eq_mixop.eq_6 m1 m2 h1 h2 h3 h4 h5]
    simp only [Bool.false_eq_true, false_iff]
    intro heq; subst heq
    cases m1 <;>
      first
      | exact h1 _ _ rfl rfl | exact h2 _ _ rfl rfl | exact h3 _ _ _ _ _ _ rfl rfl
      | exact h4 _ _ _ _ _ _ rfl rfl | exact h5 _ _ rfl rfl

@[simp] theorem ocaml_eq_mixop_refl {α : Type} [BEq α] [LawfulBEq α] (m : Mixop.Mixop α) :
    ocaml_eq_mixop m m = true := (ocaml_eq_mixop_iff m m).2 rfl

theorem atom_compare'_eq_symm (a b : Atom.Atom') (h : Atom.compare' a b = .eq) : Atom.compare' b a = .eq := by
  unfold Atom.compare' at h ⊢
  split at h <;> (try split) <;> simp_all

theorem list_compare_eq_symm {cmp : α → α → Ordering} (hc : ∀ a b, cmp a b = .eq → cmp b a = .eq) :
    ∀ (l1 l2 : List α), Mixop.list_compare cmp l1 l2 = .eq → Mixop.list_compare cmp l2 l1 = .eq
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Mixop.list_compare] at h
  | _ :: _, [], h => by simp [Mixop.list_compare] at h
  | a :: as, b :: bs, h => by
    simp only [Mixop.list_compare] at h ⊢
    split at h
    · rename_i hab
      rw [hc a b hab]
      exact list_compare_eq_symm hc as bs h
    · simp_all

/-- `Mixop.eq` (comparison of the flattened atom groups) is symmetric. -/
theorem mixop_eq_comm {α β : Type} (m1 : Mixop.Mixop α) (m2 : Mixop.Mixop β) : Mixop.eq m1 m2 = Mixop.eq m2 m1 := by
  have h : ∀ {α β : Type} (m1 : Mixop.Mixop α) (m2 : Mixop.Mixop β), Mixop.eq m1 m2 = true → Mixop.eq m2 m1 = true := by
    intro α β m1 m2
    simp only [Mixop.eq, Mixop.compare, beq_iff_eq]
    exact list_compare_eq_symm (list_compare_eq_symm (fun a b => atom_compare'_eq_symm a.it b.it)) _ _
  cases h1 : Mixop.eq m1 m2 <;> cases h2 : Mixop.eq m2 m1 <;> simp_all [h m1 m2, h m2 m1]

theorem eq_id_comm (x1 x2 : Ident) : eq_id x1 x2 = eq_id x2 x1 := by
  simp only [eq_id]; exact BEq.comm

theorem eq_atom_comm (a1 a2 : Atom) : eq_atom a1 a2 = eq_atom a2 a1 := Atom.eq_symm a1 a2

theorem eq_mixop_comm (op1 op2 : Mixop) : eq_mixop op1 op2 = eq_mixop op2 op1 := mixop_eq_comm op1 op2

@[simp] theorem eq_id_self (x : Ident) : eq_id x x = true := by simp [eq_id]
@[simp] theorem eq_atom_self (a : Atom) : eq_atom a a = true := Atom.eq_refl a
@[simp] theorem eq_mixop_self (op : Mixop) : eq_mixop op op = true := Mixop.eq_refl op
@[simp] theorem mixop_eq_self {α : Type} (m : Mixop.Mixop α) : Mixop.eq m m = true := Mixop.eq_refl m

theorem eq_opt_eq_id_comm (xo1 xo2 : Option Ident) : eq_opt eq_id xo1 xo2 = eq_opt eq_id xo2 xo1 := by
  cases xo1 <;> cases xo2 <;> simp [eq_opt, eq_id_comm]

@[simp] theorem eq_opt_eq_id_self (xo : Option Ident) : eq_opt eq_id xo xo = true := by
  cases xo <;> simp [eq_opt]

/-! ### One-layer unfolding of the structural equality on phrases -/

theorem typ_it_mk (it : Typ') (r : Region) : (Typ.mk it r).it = it := rfl
theorem typ_at_mk (it : Typ') (r : Region) : (Typ.mk it r).at_ = r := rfl
theorem exp_it_mk (it : Exp') (r : Region) (n : Typ) : (Exp.mk it r n).it = it := rfl
theorem exp_at_mk (it : Exp') (r : Region) (n : Typ) : (Exp.mk it r n).at_ = r := rfl
theorem exp_note_mk (it : Exp') (r : Region) (n : Typ) : (Exp.mk it r n).note = n := rfl
theorem path_it_mk (it : Path') (r : Region) (n : Typ) : (Path.mk it r n).it = it := rfl
theorem path_at_mk (it : Path') (r : Region) (n : Typ) : (Path.mk it r n).at_ = r := rfl
theorem path_note_mk (it : Path') (r : Region) (n : Typ) : (Path.mk it r n).note = n := rfl
theorem sym_it_mk (it : Sym') (r : Region) : (Sym.mk it r).it = it := rfl
theorem sym_at_mk (it : Sym') (r : Region) : (Sym.mk it r).at_ = r := rfl
theorem arg_it_mk (it : Arg') (r : Region) : (Arg.mk it r).it = it := rfl
theorem arg_at_mk (it : Arg') (r : Region) : (Arg.mk it r).at_ = r := rfl
theorem param_it_mk (it : Param') (r : Region) : (Param.mk it r).it = it := rfl
theorem param_at_mk (it : Param') (r : Region) : (Param.mk it r).at_ = r := rfl
theorem prem_it_mk (it : Prem') (r : Region) : (Prem.mk it r).it = it := rfl
theorem prem_at_mk (it : Prem') (r : Region) : (Prem.mk it r).at_ = r := rfl

theorem ocaml_eq_typ_eq_it (t1 t2 : Typ) : ocaml_eq_typ t1 t2 = (ocaml_eq_typ' t1.it t2.it && t1.at_ == t2.at_) := by
  cases t1; cases t2; simp only [ocaml_eq_typ, typ_it_mk, typ_at_mk]
theorem ocaml_eq_exp_eq_it (e1 e2 : Exp) :
    ocaml_eq_exp e1 e2 = (ocaml_eq_exp' e1.it e2.it && e1.at_ == e2.at_ && ocaml_eq_typ e1.note e2.note) := by
  cases e1; cases e2; simp only [ocaml_eq_exp, exp_it_mk, exp_at_mk, exp_note_mk]
theorem ocaml_eq_path_eq_it (p1 p2 : Path) :
    ocaml_eq_path p1 p2 = (ocaml_eq_path' p1.it p2.it && p1.at_ == p2.at_ && ocaml_eq_typ p1.note p2.note) := by
  cases p1; cases p2; simp only [ocaml_eq_path, path_it_mk, path_at_mk, path_note_mk]
theorem ocaml_eq_sym_eq_it (g1 g2 : Sym) : ocaml_eq_sym g1 g2 = (ocaml_eq_sym' g1.it g2.it && g1.at_ == g2.at_) := by
  cases g1; cases g2; simp only [ocaml_eq_sym, sym_it_mk, sym_at_mk]
theorem ocaml_eq_arg_eq_it (a1 a2 : Arg) : ocaml_eq_arg a1 a2 = (ocaml_eq_arg' a1.it a2.it && a1.at_ == a2.at_) := by
  cases a1; cases a2; simp only [ocaml_eq_arg, arg_it_mk, arg_at_mk]
theorem ocaml_eq_param_eq_it (p1 p2 : Param) :
    ocaml_eq_param p1 p2 = (ocaml_eq_param' p1.it p2.it && p1.at_ == p2.at_) := by
  cases p1; cases p2; simp only [ocaml_eq_param, param_it_mk, param_at_mk]
theorem ocaml_eq_prem_eq_it (p1 p2 : Prem) :
    ocaml_eq_prem p1 p2 = (ocaml_eq_prem' p1.it p2.it && p1.at_ == p2.at_) := by
  cases p1; cases p2; simp only [ocaml_eq_prem, prem_it_mk, prem_at_mk]

end Lemmas

/-- (no OCaml counterpart) One layer of unfolding of `Il.Eq` and of the structural equality on constructor
applications (calls on variables stay folded, so that induction hypotheses apply), for the proofs below. -/
local macro "eq_layer" : tactic => `(tactic| simp only [eq_iter, eq_typ, eq_exp, eq_expfield, eq_path, eq_iterexp,
  eq_sym, eq_arg, eq_param, eq_prem, eq_id, eq_atom, eq_mixop, Atom.eq,
  ocaml_eq_iter, ocaml_eq_typ, ocaml_eq_typ', ocaml_eq_exp, ocaml_eq_exp', ocaml_eq_path, ocaml_eq_path',
  ocaml_eq_iterexp, ocaml_eq_sym, ocaml_eq_sym', ocaml_eq_arg, ocaml_eq_arg', ocaml_eq_param, ocaml_eq_param',
  ocaml_eq_prem, ocaml_eq_prem', ocaml_eq_mixop_iff,
  typ_it_mk, typ_at_mk, exp_it_mk, exp_at_mk, exp_note_mk, path_it_mk, path_at_mk, path_note_mk, sym_it_mk,
  sym_at_mk, arg_it_mk, arg_at_mk, param_it_mk, param_at_mk, prem_it_mk, prem_at_mk,
  eq_pair_wf, eq_opt_some_some, eq_opt_none_none, eq_opt_none_some, eq_opt_some_none,
  Bool.and_eq_true, beq_iff_eq, and_imp])

/-- (no OCaml counterpart) As `eq_layer`, and also unfolds the structural equality on phrase variables to its
`it`-level (`ocaml_eq_exp e1 e2 ↦ ocaml_eq_exp' e1.it e2.it && …`). -/
local macro "eq_layer_it" : tactic => `(tactic| simp only [ocaml_eq_typ_eq_it, ocaml_eq_exp_eq_it,
  ocaml_eq_path_eq_it, ocaml_eq_sym_eq_it, ocaml_eq_arg_eq_it, ocaml_eq_param_eq_it, ocaml_eq_prem_eq_it,
  Bool.and_eq_true, beq_iff_eq, and_imp])

/-- (no OCaml counterpart) Unfolding of the NaN-freedom predicates on constructor applications. -/
local macro "nan_layer" : tactic => `(tactic| simp only [nan_free_iter, nan_free_typ, nan_free_typ', nan_free_exp,
  nan_free_exp', nan_free_path, nan_free_path', nan_free_iterexp, nan_free_sym, nan_free_sym', nan_free_arg,
  nan_free_arg', nan_free_param, nan_free_param', nan_free_prem, nan_free_prem',
  List.all_eq_true, Bool.and_eq_true, and_imp])

/-- (no OCaml counterpart) Turn the case's premise `h` into separate hypotheses and split the goal. -/
local macro "prep_case" : tactic => `(tactic| (
  rename_i h; revert h
  try nan_layer
  try eq_layer
  try simp only [num_beq_self, num_beq_comm, beq_self_eq_true, and_true, true_and, and_imp]
  intros
  and_intros))

/-- (no OCaml counterpart) As `prep_case`, with the structural equality on phrase variables unfolded to `it`-level. -/
local macro "prep_case_it" : tactic => `(tactic| (
  rename_i h; revert h
  try eq_layer
  try eq_layer_it
  try simp only [beq_self_eq_true, and_true, true_and, and_imp]
  intros
  and_intros))

/-! ### OCaml's `=` is reflexive on NaN-free terms and symmetric -/

theorem ocaml_eq_refl_knot :
    (∀ i : Iter, nan_free_iter i = true → ocaml_eq_iter i i = true) ∧
    (∀ e : Exp, nan_free_exp e = true → ocaml_eq_exp e e = true) ∧
    (∀ t : Typ, nan_free_typ t = true → ocaml_eq_typ t t = true) ∧
    (∀ t : Typ', nan_free_typ' t = true → ocaml_eq_typ' t t = true) ∧
    (∀ a : Arg, nan_free_arg a = true → ocaml_eq_arg a a = true) ∧
    (∀ a : Arg', nan_free_arg' a = true → ocaml_eq_arg' a a = true) ∧
    (∀ g : Sym, nan_free_sym g = true → ocaml_eq_sym g g = true) ∧
    (∀ g : Sym', nan_free_sym' g = true → ocaml_eq_sym' g g = true) ∧
    (∀ ie : Iterexp, nan_free_iterexp ie = true → ocaml_eq_iterexp ie ie = true) ∧
    (∀ e : Exp', nan_free_exp' e = true → ocaml_eq_exp' e e = true) ∧
    (∀ p : Path, nan_free_path p = true → ocaml_eq_path p p = true) ∧
    (∀ p : Path', nan_free_path' p = true → ocaml_eq_path' p p = true) := by
  apply nan_free_iter.mutual_induct
  all_goals intros
  all_goals prep_case
  all_goals first
    | (simp_all; done)
    | (apply eq_list_refl; intro x hx; try simp only [eq_pair_wf, Bool.and_eq_true, beq_self_eq_true, true_and]
       solve_by_elim)

theorem ocaml_eq_symm_knot :
    (∀ i1 i2 : Iter, ocaml_eq_iter i1 i2 = true → ocaml_eq_iter i2 i1 = true) ∧
    (∀ e1 e2 : Exp, ocaml_eq_exp e1 e2 = true → ocaml_eq_exp e2 e1 = true) ∧
    (∀ t1 t2 : Typ, ocaml_eq_typ t1 t2 = true → ocaml_eq_typ t2 t1 = true) ∧
    (∀ t1 t2 : Typ', ocaml_eq_typ' t1 t2 = true → ocaml_eq_typ' t2 t1 = true) ∧
    (∀ a1 a2 : Arg, ocaml_eq_arg a1 a2 = true → ocaml_eq_arg a2 a1 = true) ∧
    (∀ a1 a2 : Arg', ocaml_eq_arg' a1 a2 = true → ocaml_eq_arg' a2 a1 = true) ∧
    (∀ g1 g2 : Sym, ocaml_eq_sym g1 g2 = true → ocaml_eq_sym g2 g1 = true) ∧
    (∀ g1 g2 : Sym', ocaml_eq_sym' g1 g2 = true → ocaml_eq_sym' g2 g1 = true) ∧
    (∀ ie1 ie2 : Iterexp, ocaml_eq_iterexp ie1 ie2 = true → ocaml_eq_iterexp ie2 ie1 = true) ∧
    (∀ e1 e2 : Exp', ocaml_eq_exp' e1 e2 = true → ocaml_eq_exp' e2 e1 = true) ∧
    (∀ p1 p2 : Path, ocaml_eq_path p1 p2 = true → ocaml_eq_path p2 p1 = true) ∧
    (∀ p1 p2 : Path', ocaml_eq_path' p1 p2 = true → ocaml_eq_path' p2 p1 = true) := by
  apply ocaml_eq_iter.mutual_induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [ocaml_eq_iter.eq_5] at h <;> first | assumption | simp at h)
    | (rename_i h; rw [ocaml_eq_typ'.eq_7] at h <;> first | assumption | simp at h)
    | (rename_i h; rw [ocaml_eq_exp'.eq_31] at h <;> first | assumption | simp at h)
    | (rename_i h; rw [ocaml_eq_path'.eq_5] at h <;> first | assumption | simp at h)
    | (rename_i h; rw [ocaml_eq_sym'.eq_10] at h <;> first | assumption | simp at h)
    | (rename_i h; rw [ocaml_eq_arg'.eq_5] at h <;> first | assumption | simp at h)
    | prep_case
  all_goals first
    | (simp_all; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy
       first
       | solve_by_elim
       | (simp only [eq_pair_wf, Bool.and_eq_true, beq_iff_eq] at hxy ⊢
          obtain ⟨h1, h2⟩ := hxy; exact ⟨h1.symm, by solve_by_elim⟩))
    | (rename_i eo1 eo2 h1 h2 h; cases eo1 <;> cases eo2 <;> simp_all [eq_opt])

section Corollaries

theorem ocaml_eq_iter_refl (i : Iter) : nan_free_iter i = true → ocaml_eq_iter i i = true :=
  ocaml_eq_refl_knot.1 i
theorem ocaml_eq_exp_refl (e : Exp) : nan_free_exp e = true → ocaml_eq_exp e e = true :=
  ocaml_eq_refl_knot.2.1 e
theorem ocaml_eq_typ_refl (t : Typ) : nan_free_typ t = true → ocaml_eq_typ t t = true :=
  ocaml_eq_refl_knot.2.2.1 t
theorem ocaml_eq_typ'_refl (t : Typ') : nan_free_typ' t = true → ocaml_eq_typ' t t = true :=
  ocaml_eq_refl_knot.2.2.2.1 t
theorem ocaml_eq_arg_refl (a : Arg) : nan_free_arg a = true → ocaml_eq_arg a a = true :=
  ocaml_eq_refl_knot.2.2.2.2.1 a
theorem ocaml_eq_arg'_refl (a : Arg') : nan_free_arg' a = true → ocaml_eq_arg' a a = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.1 a
theorem ocaml_eq_sym_refl (g : Sym) : nan_free_sym g = true → ocaml_eq_sym g g = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.1 g
theorem ocaml_eq_sym'_refl (g : Sym') : nan_free_sym' g = true → ocaml_eq_sym' g g = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.2.1 g
theorem ocaml_eq_iterexp_refl (ie : Iterexp) : nan_free_iterexp ie = true → ocaml_eq_iterexp ie ie = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.2.2.1 ie
theorem ocaml_eq_exp'_refl (e : Exp') : nan_free_exp' e = true → ocaml_eq_exp' e e = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.2.2.2.1 e
theorem ocaml_eq_path_refl (p : Path) : nan_free_path p = true → ocaml_eq_path p p = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.2.2.2.2.1 p
theorem ocaml_eq_path'_refl (p : Path') : nan_free_path' p = true → ocaml_eq_path' p p = true :=
  ocaml_eq_refl_knot.2.2.2.2.2.2.2.2.2.2.2 p

theorem ocaml_eq_iter_symm (i1 i2 : Iter) : ocaml_eq_iter i1 i2 = true → ocaml_eq_iter i2 i1 = true :=
  ocaml_eq_symm_knot.1 i1 i2
theorem ocaml_eq_exp_symm (e1 e2 : Exp) : ocaml_eq_exp e1 e2 = true → ocaml_eq_exp e2 e1 = true :=
  ocaml_eq_symm_knot.2.1 e1 e2
theorem ocaml_eq_typ_symm (t1 t2 : Typ) : ocaml_eq_typ t1 t2 = true → ocaml_eq_typ t2 t1 = true :=
  ocaml_eq_symm_knot.2.2.1 t1 t2
theorem ocaml_eq_typ'_symm (t1 t2 : Typ') : ocaml_eq_typ' t1 t2 = true → ocaml_eq_typ' t2 t1 = true :=
  ocaml_eq_symm_knot.2.2.2.1 t1 t2
theorem ocaml_eq_arg_symm (a1 a2 : Arg) : ocaml_eq_arg a1 a2 = true → ocaml_eq_arg a2 a1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.1 a1 a2
theorem ocaml_eq_arg'_symm (a1 a2 : Arg') : ocaml_eq_arg' a1 a2 = true → ocaml_eq_arg' a2 a1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.1 a1 a2
theorem ocaml_eq_sym_symm (g1 g2 : Sym) : ocaml_eq_sym g1 g2 = true → ocaml_eq_sym g2 g1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.1 g1 g2
theorem ocaml_eq_sym'_symm (g1 g2 : Sym') : ocaml_eq_sym' g1 g2 = true → ocaml_eq_sym' g2 g1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.2.1 g1 g2
theorem ocaml_eq_iterexp_symm (ie1 ie2 : Iterexp) :
    ocaml_eq_iterexp ie1 ie2 = true → ocaml_eq_iterexp ie2 ie1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.2.2.1 ie1 ie2
theorem ocaml_eq_exp'_symm (e1 e2 : Exp') : ocaml_eq_exp' e1 e2 = true → ocaml_eq_exp' e2 e1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.2.2.2.1 e1 e2
theorem ocaml_eq_path_symm (p1 p2 : Path) : ocaml_eq_path p1 p2 = true → ocaml_eq_path p2 p1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.2.2.2.2.1 p1 p2
theorem ocaml_eq_path'_symm (p1 p2 : Path') : ocaml_eq_path' p1 p2 = true → ocaml_eq_path' p2 p1 = true :=
  ocaml_eq_symm_knot.2.2.2.2.2.2.2.2.2.2.2 p1 p2

end Corollaries

theorem ocaml_eq_param_refl_knot :
    (∀ p : Param, nan_free_param p = true → ocaml_eq_param p p = true) ∧
    (∀ p : Param', nan_free_param' p = true → ocaml_eq_param' p p = true) := by
  apply nan_free_param.mutual_induct
  all_goals intros
  all_goals prep_case
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [ocaml_eq_typ_refl]; done)
    | (apply eq_list_refl; intro x hx; solve_by_elim)

theorem ocaml_eq_param_refl (p : Param) : nan_free_param p = true → ocaml_eq_param p p = true :=
  ocaml_eq_param_refl_knot.1 p
theorem ocaml_eq_param'_refl (p : Param') : nan_free_param' p = true → ocaml_eq_param' p p = true :=
  ocaml_eq_param_refl_knot.2 p

theorem ocaml_eq_param_symm_knot :
    (∀ p1 p2 : Param, ocaml_eq_param p1 p2 = true → ocaml_eq_param p2 p1 = true) ∧
    (∀ p1 p2 : Param', ocaml_eq_param' p1 p2 = true → ocaml_eq_param' p2 p1 = true) := by
  apply ocaml_eq_param.mutual_induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [ocaml_eq_param'.eq_5] at h <;> first | assumption | simp at h)
    | prep_case
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [ocaml_eq_typ_symm]; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy; solve_by_elim)

theorem ocaml_eq_param_symm (p1 p2 : Param) : ocaml_eq_param p1 p2 = true → ocaml_eq_param p2 p1 = true :=
  ocaml_eq_param_symm_knot.1 p1 p2
theorem ocaml_eq_param'_symm (p1 p2 : Param') : ocaml_eq_param' p1 p2 = true → ocaml_eq_param' p2 p1 = true :=
  ocaml_eq_param_symm_knot.2 p1 p2

theorem ocaml_eq_prem_refl_knot :
    (∀ p : Prem, nan_free_prem p = true → ocaml_eq_prem p p = true) ∧
    (∀ p : Prem', nan_free_prem' p = true → ocaml_eq_prem' p p = true) := by
  apply nan_free_prem.mutual_induct
  all_goals intros
  all_goals prep_case
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [ocaml_eq_exp_refl, ocaml_eq_iterexp_refl]; done)
    | (apply eq_list_refl; intro x hx; solve_by_elim [ocaml_eq_arg_refl, ocaml_eq_param_refl])

theorem ocaml_eq_prem_refl (p : Prem) : nan_free_prem p = true → ocaml_eq_prem p p = true :=
  ocaml_eq_prem_refl_knot.1 p
theorem ocaml_eq_prem'_refl (p : Prem') : nan_free_prem' p = true → ocaml_eq_prem' p p = true :=
  ocaml_eq_prem_refl_knot.2 p

theorem ocaml_eq_prem_symm_knot :
    (∀ p1 p2 : Prem, ocaml_eq_prem p1 p2 = true → ocaml_eq_prem p2 p1 = true) ∧
    (∀ p1 p2 : Prem', ocaml_eq_prem' p1 p2 = true → ocaml_eq_prem' p2 p1 = true) := by
  apply ocaml_eq_prem.mutual_induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [ocaml_eq_prem'.eq_7] at h <;> first | assumption | simp at h)
    | prep_case
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [ocaml_eq_exp_symm, ocaml_eq_iterexp_symm]; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy;
       solve_by_elim [ocaml_eq_arg_symm, ocaml_eq_param_symm])

theorem ocaml_eq_prem_symm (p1 p2 : Prem) : ocaml_eq_prem p1 p2 = true → ocaml_eq_prem p2 p1 = true :=
  ocaml_eq_prem_symm_knot.1 p1 p2
theorem ocaml_eq_prem'_symm (p1 p2 : Prem') : ocaml_eq_prem' p1 p2 = true → ocaml_eq_prem' p2 p1 = true :=
  ocaml_eq_prem_symm_knot.2 p1 p2

/-! ### `Il.Eq` is implied by OCaml's `=` on the `it` level (regions and notes of the top node do not matter) -/

theorem eq_of_ocaml_eq_knot :
    (∀ i1 i2 : Iter, ocaml_eq_iter i1 i2 = true → eq_iter i1 i2 = true) ∧
    (∀ e1 e2 : Exp, ocaml_eq_exp' e1.it e2.it = true → eq_exp e1 e2 = true) ∧
    (∀ t1 t2 : Typ, ocaml_eq_typ' t1.it t2.it = true → eq_typ t1 t2 = true) ∧
    (∀ a1 a2 : Arg, ocaml_eq_arg' a1.it a2.it = true → eq_arg a1 a2 = true) ∧
    (∀ g1 g2 : Sym, ocaml_eq_sym' g1.it g2.it = true → eq_sym g1 g2 = true) ∧
    (∀ ie1 ie2 : Iterexp, ocaml_eq_iterexp ie1 ie2 = true → eq_iterexp ie1 ie2 = true) ∧
    (∀ ef1 ef2 : Expfield, eq_pair (· == ·) ocaml_eq_exp ef1 ef2 = true → eq_expfield ef1 ef2 = true) ∧
    (∀ p1 p2 : Path, ocaml_eq_path' p1.it p2.it = true → eq_path p1 p2 = true) := by
  apply eq_iter.mutual_induct
  all_goals intros
  all_goals first
    | (rw [eq_iter.eq_2] <;> assumption)
    | (rw [eq_exp.eq_27] <;> assumption)
    | (rw [eq_typ.eq_4] <;> assumption)
    | (rw [eq_path.eq_5] <;> assumption)
    | (rw [eq_sym.eq_7] <;> assumption)
    | (rename_i a1 a2 h1 h2 h3 h4 h
       rw [eq_arg.eq_5 a1 a2 h1 h2 h3 h4]
       rcases a1 with ⟨it1, r1⟩; rcases a2 with ⟨it2, r2⟩
       cases it1 <;> cases it2 <;>
         first
         | exact (h1 _ _ _ _ rfl rfl).elim | exact (h2 _ _ _ _ rfl rfl).elim
         | exact (h3 _ _ _ _ rfl rfl).elim | exact (h4 _ _ _ _ rfl rfl).elim
         | simp [ocaml_eq_arg', arg_it_mk] at h)
    | prep_case_it
  all_goals first
    | (simp_all; done)
    | (apply eq_list_imp _ (by assumption); intro x hx y hxy
       first
       | solve_by_elim
       | (revert hxy
          simp only [eq_pair_wf, eq_id, ocaml_eq_typ_eq_it, ocaml_eq_exp_eq_it, ocaml_eq_sym_eq_it,
            ocaml_eq_arg_eq_it, Bool.and_eq_true, beq_iff_eq, and_imp]
          intros; and_intros <;> first | solve_by_elim | simp_all))
    | (rename_i eo1 eo2 h1 h2 h; cases eo1 <;> cases eo2 <;> simp_all [eq_opt])

section Corollaries2

theorem eq_iter_of_ocaml_eq (i1 i2 : Iter) : ocaml_eq_iter i1 i2 = true → eq_iter i1 i2 = true :=
  eq_of_ocaml_eq_knot.1 i1 i2
theorem eq_exp_of_ocaml_eq (e1 e2 : Exp) : ocaml_eq_exp' e1.it e2.it = true → eq_exp e1 e2 = true :=
  eq_of_ocaml_eq_knot.2.1 e1 e2
theorem eq_typ_of_ocaml_eq (t1 t2 : Typ) : ocaml_eq_typ' t1.it t2.it = true → eq_typ t1 t2 = true :=
  eq_of_ocaml_eq_knot.2.2.1 t1 t2
theorem eq_arg_of_ocaml_eq (a1 a2 : Arg) : ocaml_eq_arg' a1.it a2.it = true → eq_arg a1 a2 = true :=
  eq_of_ocaml_eq_knot.2.2.2.1 a1 a2
theorem eq_sym_of_ocaml_eq (g1 g2 : Sym) : ocaml_eq_sym' g1.it g2.it = true → eq_sym g1 g2 = true :=
  eq_of_ocaml_eq_knot.2.2.2.2.1 g1 g2
theorem eq_iterexp_of_ocaml_eq (ie1 ie2 : Iterexp) :
    ocaml_eq_iterexp ie1 ie2 = true → eq_iterexp ie1 ie2 = true :=
  eq_of_ocaml_eq_knot.2.2.2.2.2.1 ie1 ie2
theorem eq_expfield_of_ocaml_eq (ef1 ef2 : Expfield) :
    eq_pair (· == ·) ocaml_eq_exp ef1 ef2 = true → eq_expfield ef1 ef2 = true :=
  eq_of_ocaml_eq_knot.2.2.2.2.2.2.1 ef1 ef2
theorem eq_path_of_ocaml_eq (p1 p2 : Path) : ocaml_eq_path' p1.it p2.it = true → eq_path p1 p2 = true :=
  eq_of_ocaml_eq_knot.2.2.2.2.2.2.2 p1 p2

theorem eq_typ_of_ocaml_eq_typ (t1 t2 : Typ) (h : ocaml_eq_typ t1 t2 = true) : eq_typ t1 t2 = true :=
  eq_typ_of_ocaml_eq t1 t2 (by rw [ocaml_eq_typ_eq_it] at h; simp_all)
theorem eq_exp_of_ocaml_eq_exp (e1 e2 : Exp) (h : ocaml_eq_exp e1 e2 = true) : eq_exp e1 e2 = true :=
  eq_exp_of_ocaml_eq e1 e2 (by rw [ocaml_eq_exp_eq_it] at h; simp_all)
theorem eq_arg_of_ocaml_eq_arg (a1 a2 : Arg) (h : ocaml_eq_arg a1 a2 = true) : eq_arg a1 a2 = true :=
  eq_arg_of_ocaml_eq a1 a2 (by rw [ocaml_eq_arg_eq_it] at h; simp_all)
theorem eq_sym_of_ocaml_eq_sym (g1 g2 : Sym) (h : ocaml_eq_sym g1 g2 = true) : eq_sym g1 g2 = true :=
  eq_sym_of_ocaml_eq g1 g2 (by rw [ocaml_eq_sym_eq_it] at h; simp_all)
theorem eq_path_of_ocaml_eq_path (p1 p2 : Path) (h : ocaml_eq_path p1 p2 = true) : eq_path p1 p2 = true :=
  eq_path_of_ocaml_eq p1 p2 (by rw [ocaml_eq_path_eq_it] at h; simp_all)

end Corollaries2

theorem eq_param_of_ocaml_eq : ∀ p1 p2 : Param, ocaml_eq_param' p1.it p2.it = true → eq_param p1 p2 = true := by
  apply eq_param.induct
  all_goals intros
  all_goals first
    | (rename_i p1 p2 h1 h2 h3 h4 h
       rw [eq_param.eq_5 p1 p2 h1 h2 h3 h4]
       rcases p1 with ⟨it1, r1⟩; rcases p2 with ⟨it2, r2⟩
       cases it1 <;> cases it2 <;>
         first
         | exact (h1 _ _ _ _ _ _ rfl rfl).elim | exact (h2 _ _ _ _ rfl rfl).elim
         | exact (h3 _ _ _ _ _ _ _ _ rfl rfl).elim | exact (h4 _ _ _ _ _ _ _ _ rfl rfl).elim
         | simp [ocaml_eq_param', param_it_mk] at h)
    | prep_case_it
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [eq_typ_of_ocaml_eq]; done)
    | (apply eq_list_imp _ (by assumption); intro x hx y hxy
       revert hxy; simp only [ocaml_eq_param_eq_it, Bool.and_eq_true, beq_iff_eq, and_imp]
       intros; solve_by_elim)

theorem eq_param_of_ocaml_eq_param (p1 p2 : Param) (h : ocaml_eq_param p1 p2 = true) : eq_param p1 p2 = true :=
  eq_param_of_ocaml_eq p1 p2 (by rw [ocaml_eq_param_eq_it] at h; simp_all)

theorem eq_prem_of_ocaml_eq : ∀ p1 p2 : Prem, ocaml_eq_prem' p1.it p2.it = true → eq_prem p1 p2 = true := by
  apply eq_prem.induct
  all_goals intros
  all_goals first
    | (rw [eq_prem.eq_5] <;> assumption)
    | prep_case_it
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [eq_exp_of_ocaml_eq, eq_iterexp_of_ocaml_eq]; done)
    | (apply eq_list_imp _ (by assumption); intro x hx y hxy
       solve_by_elim [eq_arg_of_ocaml_eq_arg, eq_param_of_ocaml_eq_param])

/-! ### Reflexivity of `Il.Eq` (side condition: no NaN literal; see `eq_exp_nan` for why it is needed) -/

theorem eq_iter_refl (i : Iter) (h : nan_free_iter i = true) : eq_iter i i = true :=
  eq_iter_of_ocaml_eq i i (ocaml_eq_iter_refl i h)
theorem eq_typ_refl (t : Typ) (h : nan_free_typ t = true) : eq_typ t t = true :=
  eq_typ_of_ocaml_eq_typ t t (ocaml_eq_typ_refl t h)
theorem eq_exp_refl (e : Exp) (h : nan_free_exp e = true) : eq_exp e e = true :=
  eq_exp_of_ocaml_eq_exp e e (ocaml_eq_exp_refl e h)
theorem eq_expfield_refl (ef : Expfield) (h : nan_free_exp ef.2 = true) : eq_expfield ef ef = true :=
  eq_expfield_of_ocaml_eq ef ef (by simp [eq_pair_wf, ocaml_eq_exp_refl ef.2 h])
theorem eq_path_refl (p : Path) (h : nan_free_path p = true) : eq_path p p = true :=
  eq_path_of_ocaml_eq_path p p (ocaml_eq_path_refl p h)
theorem eq_iterexp_refl (ie : Iterexp) (h : nan_free_iterexp ie = true) : eq_iterexp ie ie = true :=
  eq_iterexp_of_ocaml_eq ie ie (ocaml_eq_iterexp_refl ie h)
theorem eq_sym_refl (g : Sym) (h : nan_free_sym g = true) : eq_sym g g = true :=
  eq_sym_of_ocaml_eq_sym g g (ocaml_eq_sym_refl g h)
theorem eq_arg_refl (a : Arg) (h : nan_free_arg a = true) : eq_arg a a = true :=
  eq_arg_of_ocaml_eq_arg a a (ocaml_eq_arg_refl a h)
theorem eq_param_refl (p : Param) (h : nan_free_param p = true) : eq_param p p = true :=
  eq_param_of_ocaml_eq_param p p (ocaml_eq_param_refl p h)
theorem eq_prem_refl (p : Prem) (h : nan_free_prem p = true) : eq_prem p p = true :=
  eq_prem_of_ocaml_eq p p (by have := ocaml_eq_prem_refl p h; rw [ocaml_eq_prem_eq_it] at this; simp_all)

theorem eq_typfield_refl (tf : Typfield) (h : nan_free_typfield tf = true) : eq_typfield tf tf = true := by
  obtain ⟨a, ⟨t, qs, prems⟩, hs⟩ := tf
  simp only [nan_free_typfield, eq_typfield, Bool.and_eq_true, List.all_eq_true, eq_atom_self, true_and] at h ⊢
  exact ⟨⟨eq_typ_refl t h.1.1, eq_list_refl (fun q hq => eq_param_refl q (h.1.2 q hq))⟩,
    eq_list_refl (fun p hp => eq_prem_refl p (h.2 p hp))⟩

theorem eq_typcase_refl (tc : Typcase) (h : nan_free_typcase tc = true) : eq_typcase tc tc = true := by
  obtain ⟨op, ⟨t, qs, prems⟩, hs⟩ := tc
  simp only [nan_free_typcase, eq_typcase, Bool.and_eq_true, List.all_eq_true, eq_mixop_self, true_and] at h ⊢
  exact ⟨⟨eq_typ_refl t h.1.1, eq_list_refl (fun q hq => eq_param_refl q (h.1.2 q hq))⟩,
    eq_list_refl (fun p hp => eq_prem_refl p (h.2 p hp))⟩

theorem eq_deftyp_refl (dt : Deftyp) (h : nan_free_deftyp dt = true) : eq_deftyp dt dt = true := by
  obtain ⟨it, r⟩ := dt
  cases it <;> simp only [nan_free_deftyp, eq_deftyp, List.all_eq_true] at h ⊢
  · exact eq_typ_refl _ h
  · exact eq_list_refl (fun tf htf => eq_typfield_refl tf (h tf htf))
  · exact eq_list_refl (fun tc htc => eq_typcase_refl tc (h tc htc))

/-! ### Symmetry of `Il.Eq` (no side condition) -/

theorem eq_symm_knot :
    (∀ i1 i2 : Iter, eq_iter i1 i2 = true → eq_iter i2 i1 = true) ∧
    (∀ e1 e2 : Exp, eq_exp e1 e2 = true → eq_exp e2 e1 = true) ∧
    (∀ t1 t2 : Typ, eq_typ t1 t2 = true → eq_typ t2 t1 = true) ∧
    (∀ a1 a2 : Arg, eq_arg a1 a2 = true → eq_arg a2 a1 = true) ∧
    (∀ g1 g2 : Sym, eq_sym g1 g2 = true → eq_sym g2 g1 = true) ∧
    (∀ ie1 ie2 : Iterexp, eq_iterexp ie1 ie2 = true → eq_iterexp ie2 ie1 = true) ∧
    (∀ ef1 ef2 : Expfield, eq_expfield ef1 ef2 = true → eq_expfield ef2 ef1 = true) ∧
    (∀ p1 p2 : Path, eq_path p1 p2 = true → eq_path p2 p1 = true) := by
  apply eq_iter.mutual_induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [eq_iter.eq_2] at h <;>
        first | assumption | exact eq_iter_of_ocaml_eq _ _ (ocaml_eq_iter_symm _ _ h))
    | (rename_i h; rw [eq_exp.eq_27] at h <;>
        first | assumption | exact eq_exp_of_ocaml_eq _ _ (ocaml_eq_exp'_symm _ _ h))
    | (rename_i h; rw [eq_typ.eq_4] at h <;>
        first | assumption | exact eq_typ_of_ocaml_eq _ _ (ocaml_eq_typ'_symm _ _ h))
    | (rename_i h; rw [eq_path.eq_5] at h <;>
        first | assumption | exact eq_path_of_ocaml_eq _ _ (ocaml_eq_path'_symm _ _ h))
    | (rename_i h; rw [eq_sym.eq_7] at h <;>
        first | assumption | exact eq_sym_of_ocaml_eq _ _ (ocaml_eq_sym'_symm _ _ h))
    | (rename_i h; rw [eq_arg.eq_5] at h <;> first | assumption | simp at h)
    | prep_case
  all_goals first
    | (simp_all [mixop_eq_comm, eq_opt_eq_id_comm]; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy
       first
       | solve_by_elim
       | (simp only [eq_pair_wf, eq_id, Bool.and_eq_true, beq_iff_eq] at hxy ⊢
          obtain ⟨h1, h2⟩ := hxy; exact ⟨h1.symm, by solve_by_elim⟩))
    | (rename_i eo1 eo2 h1 h2 h; cases eo1 <;> cases eo2 <;> simp_all [eq_opt])

theorem eq_iter_symm (i1 i2 : Iter) : eq_iter i1 i2 = true → eq_iter i2 i1 = true := eq_symm_knot.1 i1 i2
theorem eq_exp_symm (e1 e2 : Exp) : eq_exp e1 e2 = true → eq_exp e2 e1 = true := eq_symm_knot.2.1 e1 e2
theorem eq_typ_symm (t1 t2 : Typ) : eq_typ t1 t2 = true → eq_typ t2 t1 = true := eq_symm_knot.2.2.1 t1 t2
theorem eq_arg_symm (a1 a2 : Arg) : eq_arg a1 a2 = true → eq_arg a2 a1 = true := eq_symm_knot.2.2.2.1 a1 a2
theorem eq_sym_symm (g1 g2 : Sym) : eq_sym g1 g2 = true → eq_sym g2 g1 = true := eq_symm_knot.2.2.2.2.1 g1 g2
theorem eq_iterexp_symm (ie1 ie2 : Iterexp) : eq_iterexp ie1 ie2 = true → eq_iterexp ie2 ie1 = true :=
  eq_symm_knot.2.2.2.2.2.1 ie1 ie2
theorem eq_expfield_symm (ef1 ef2 : Expfield) : eq_expfield ef1 ef2 = true → eq_expfield ef2 ef1 = true :=
  eq_symm_knot.2.2.2.2.2.2.1 ef1 ef2
theorem eq_path_symm (p1 p2 : Path) : eq_path p1 p2 = true → eq_path p2 p1 = true :=
  eq_symm_knot.2.2.2.2.2.2.2 p1 p2

theorem eq_param_symm : ∀ p1 p2 : Param, eq_param p1 p2 = true → eq_param p2 p1 = true := by
  apply eq_param.induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [eq_param.eq_5] at h <;> first | assumption | simp at h)
    | prep_case
  all_goals first
    | (simp_all; done)
    | (solve_by_elim [eq_typ_symm]; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy; solve_by_elim)

theorem eq_prem_symm : ∀ p1 p2 : Prem, eq_prem p1 p2 = true → eq_prem p2 p1 = true := by
  apply eq_prem.induct
  all_goals intros
  all_goals first
    | (rename_i h; rw [eq_prem.eq_5] at h <;>
        first | assumption | exact eq_prem_of_ocaml_eq _ _ (ocaml_eq_prem'_symm _ _ h))
    | prep_case
  all_goals first
    | (simp_all [mixop_eq_comm]; done)
    | (solve_by_elim [eq_exp_symm, eq_iterexp_symm]; done)
    | (apply eq_list_symm _ (by assumption); intro x hx y hxy; solve_by_elim [eq_arg_symm, eq_param_symm])

theorem eq_typfield_symm (tf1 tf2 : Typfield) : eq_typfield tf1 tf2 = true → eq_typfield tf2 tf1 = true := by
  obtain ⟨a1, ⟨t1, qs1, prems1⟩, hs1⟩ := tf1
  obtain ⟨a2, ⟨t2, qs2, prems2⟩, hs2⟩ := tf2
  simp only [eq_typfield, Bool.and_eq_true]
  intro ⟨⟨⟨ha, ht⟩, hq⟩, hp⟩
  exact ⟨⟨⟨by rw [eq_atom_comm]; exact ha, eq_typ_symm _ _ ht⟩,
    eq_list_symm (fun x _ y => eq_param_symm x y) hq⟩, eq_list_symm (fun x _ y => eq_prem_symm x y) hp⟩

theorem eq_typcase_symm (tc1 tc2 : Typcase) : eq_typcase tc1 tc2 = true → eq_typcase tc2 tc1 = true := by
  obtain ⟨op1, ⟨t1, qs1, prems1⟩, hs1⟩ := tc1
  obtain ⟨op2, ⟨t2, qs2, prems2⟩, hs2⟩ := tc2
  simp only [eq_typcase, Bool.and_eq_true]
  intro ⟨⟨⟨ho, ht⟩, hq⟩, hp⟩
  exact ⟨⟨⟨by rw [eq_mixop_comm]; exact ho, eq_typ_symm _ _ ht⟩,
    eq_list_symm (fun x _ y => eq_param_symm x y) hq⟩, eq_list_symm (fun x _ y => eq_prem_symm x y) hp⟩

theorem eq_deftyp_symm (dt1 dt2 : Deftyp) : eq_deftyp dt1 dt2 = true → eq_deftyp dt2 dt1 = true := by
  obtain ⟨it1, r1⟩ := dt1
  obtain ⟨it2, r2⟩ := dt2
  cases it1 <;> cases it2 <;> simp only [eq_deftyp] <;> first
    | exact id
    | exact eq_typ_symm _ _
    | exact eq_list_symm (fun x _ y => eq_typfield_symm x y)
    | exact eq_list_symm (fun x _ y => eq_typcase_symm x y)

/-- `Il.Eq` as a Boolean equation: commutative. -/
theorem eq_exp_comm (e1 e2 : Exp) : eq_exp e1 e2 = eq_exp e2 e1 :=
  Bool.eq_iff_iff.2 ⟨eq_exp_symm _ _, eq_exp_symm _ _⟩
theorem eq_typ_comm (t1 t2 : Typ) : eq_typ t1 t2 = eq_typ t2 t1 :=
  Bool.eq_iff_iff.2 ⟨eq_typ_symm _ _, eq_typ_symm _ _⟩
theorem eq_path_comm (p1 p2 : Path) : eq_path p1 p2 = eq_path p2 p1 :=
  Bool.eq_iff_iff.2 ⟨eq_path_symm _ _, eq_path_symm _ _⟩
theorem eq_sym_comm (g1 g2 : Sym) : eq_sym g1 g2 = eq_sym g2 g1 :=
  Bool.eq_iff_iff.2 ⟨eq_sym_symm _ _, eq_sym_symm _ _⟩
theorem eq_arg_comm (a1 a2 : Arg) : eq_arg a1 a2 = eq_arg a2 a1 :=
  Bool.eq_iff_iff.2 ⟨eq_arg_symm _ _, eq_arg_symm _ _⟩
theorem eq_iter_comm (i1 i2 : Iter) : eq_iter i1 i2 = eq_iter i2 i1 :=
  Bool.eq_iff_iff.2 ⟨eq_iter_symm _ _, eq_iter_symm _ _⟩
theorem eq_iterexp_comm (ie1 ie2 : Iterexp) : eq_iterexp ie1 ie2 = eq_iterexp ie2 ie1 :=
  Bool.eq_iff_iff.2 ⟨eq_iterexp_symm _ _, eq_iterexp_symm _ _⟩
theorem eq_param_comm (p1 p2 : Param) : eq_param p1 p2 = eq_param p2 p1 :=
  Bool.eq_iff_iff.2 ⟨eq_param_symm _ _, eq_param_symm _ _⟩
theorem eq_prem_comm (p1 p2 : Prem) : eq_prem p1 p2 = eq_prem p2 p1 :=
  Bool.eq_iff_iff.2 ⟨eq_prem_symm _ _, eq_prem_symm _ _⟩
theorem eq_deftyp_comm (dt1 dt2 : Deftyp) : eq_deftyp dt1 dt2 = eq_deftyp dt2 dt1 :=
  Bool.eq_iff_iff.2 ⟨eq_deftyp_symm _ _, eq_deftyp_symm _ _⟩

/-! ### The fallbacks: where `Il.Eq` sees regions, notes and NaNs -/

/-- `IfE` has no case of its own in `eq_exp` (eq.ml:107): it falls back to OCaml's `=` on the operands, which
compares their regions and notes too. -/
theorem eq_exp_IfE (e1 e2 e3 e1' e2' e3' : Exp) (r r' : Region) (n n' : Typ) :
    eq_exp ⟨.IfE e1 e2 e3, r, n⟩ ⟨.IfE e1' e2' e3', r', n'⟩ =
      (ocaml_eq_exp e1 e1' && ocaml_eq_exp e2 e2' && ocaml_eq_exp e3 e3') := by
  rw [eq_exp.eq_27] <;> simp [ocaml_eq_exp', exp_it_mk]

/-- `NegPr` likewise (eq.ml:152). -/
theorem eq_prem_NegPr (pr1 pr2 : Prem) (r r' : Region) :
    eq_prem ⟨.NegPr pr1, r⟩ ⟨.NegPr pr2, r'⟩ = ocaml_eq_prem pr1 pr2 := by
  rw [eq_prem.eq_5] <;> simp [ocaml_eq_prem', prem_it_mk]

/-- Not reflexive on a NaN literal: OCaml's `nan = nan` is `false`. -/
theorem eq_exp_nan (r : Region) (n : Typ) :
    eq_exp ⟨.NumE (.Real Float.nan), r, n⟩ ⟨.NumE (.Real Float.nan), r, n⟩ = false := by
  rw [eq_exp.eq_27] <;> first | (simp only [ocaml_eq_exp', exp_it_mk]; decide) | simp

/-- Below an `IfE`, a different source region of a variable matters; elsewhere it does not. -/
example :
    let t : Typ := ⟨.BoolT, no_region⟩
    let x : Exp := ⟨.VarE ⟨"x", no_region⟩, no_region, t⟩
    let x' : Exp := ⟨.VarE ⟨"x", region_of_file "f"⟩, no_region, t⟩
    eq_exp x x' = true ∧
    eq_exp ⟨.TupE [x, x], no_region, t⟩ ⟨.TupE [x', x], no_region, t⟩ = true ∧
    eq_exp ⟨.IfE x x x, no_region, t⟩ ⟨.IfE x' x x, no_region, t⟩ = false := by
  refine ⟨?_, ?_, ?_⟩
  · simp [eq_exp, eq_id]
  · simp [eq_exp, eq_list, for_all2, eq_id]
  · rw [eq_exp_IfE]; simp [ocaml_eq_exp, ocaml_eq_exp']; decide

/-- Notes are ignored (outside the fallbacks): the same constructor at two different types is `eq_exp`-equal. -/
theorem eq_exp_CaseE_notes (op : Mixop) (e : Exp) (c : Check) (r1 r2 : Region) (n1 n2 : Typ)
    (h : nan_free_exp e = true) :
    eq_exp ⟨.CaseE op e c, r1, n1⟩ ⟨.CaseE op e c, r2, n2⟩ = true := by
  simp [eq_exp, eq_exp_refl e h]

end SpecTec.Il.Eq
