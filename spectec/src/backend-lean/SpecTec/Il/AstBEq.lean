/-
Total structural equality on the IL AST (`spectec/src/il/ast.ml`), equal to OCaml's polymorphic `=` on IL values
(regions, type notes, atom info and hints included). This is NOT `Il.Eq` (the equality modulo regions and notes). The
Lean backend uses it where the OCaml compares IL values with `=` (`Whole_file_analyses`).

Why this file exists (no OCaml counterpart other than the `=` primitive itself): `Il/Ast.lean` and `Xl/Mixop.lean` get
`==` on the AST types through `deriving BEq`. On mutual / nested inductives Lean implements derived `BEq` with
`partial def`s, which compute correctly but are OPAQUE in proofs (`decide`, `rfl`, `simp` cannot look inside `a == b`,
not even on closed terms: `example : ((⟨.BoolT, default⟩ : Typ) == ⟨.BoolT, default⟩) = true := by decide` fails). The
functions below are the same comparison (same truth table; `Num.Real` payloads with IEEE `==`), written by structural
recursion, so they reduce in the kernel and have equation lemmas. They are written by hand and must be kept in sync
with `Il/Ast.lean`.

Shape of the definitions:
* one function `beq_<type>` per AST type that `Whole_file_analyses` compares or that occurs in one (types and what
  they contain: expressions, paths, symbols, arguments, parameters, iterations), in the order (and in the strongly
  connected components) of `Il/Ast.lean` (the others and the sanity lemmas are pruned: see commit 5988846b5);
* one function per nested container type that contains AST values (`List Exp` ↦ `beq_exps`, `Option Exp` ↦
  `beq_exp_opt`, `Ident × Typ` ↦ `beq_typbind`, `Iterexp` ↦ `beq_iterexp`, …): structural recursion over a nested
  inductive needs them, and they are exactly `List.beq` / `Option.beq` / the `Prod` equality specialised to the element
  comparison;
* a multi-constructor type is matched on the first argument, then (per constructor) on the second: linear, not
  quadratic, in the number of constructors; leaf fields (identifiers, atoms, regions, operators, numbers) use `==`.

Deviations: none in behaviour.
-/
import SpecTec.Il.Ast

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
