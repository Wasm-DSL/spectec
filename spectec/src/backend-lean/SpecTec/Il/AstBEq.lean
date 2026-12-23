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
* one function `beq_<type>` per AST type, in the order (and in the strongly connected components) of `Il/Ast.lean`;
* one function per nested container type that contains AST values (`List Exp` ↦ `beq_exps`, `Option Exp` ↦
  `beq_exp_opt`, `Ident × Typ` ↦ `beq_typbind`, `Iterexp` ↦ `beq_iterexp`, …): structural recursion over a nested
  inductive needs them, and they are exactly `List.beq` / `Option.beq` / the `Prod` equality specialised to the element
  comparison;
* a multi-constructor type is matched on the first argument, then (per constructor) on the second: linear, not
  quadratic, in the number of constructors; leaf fields (identifiers, atoms, regions, operators, numbers) use `==`;
* `reals_<type> u : List Float` (specification only, for proofs about `beq_*`; the backend does not use them) lists
  the `Num.Real` literals of `u`, including those in type notes (`beq_*` is not reflexive on a NaN literal).

Deviations: none in behaviour.
-/
import SpecTec.Il.Ast

namespace SpecTec.Xl.Num

/-- (no OCaml counterpart; specification helper, moved here from the EL equality module of the port, which this
backend does not need) The `Real` payload of a number literal, as a list: the only place where a `Float` enters the
ASTs. -/
def reals_num : Num → List Float
  | .Real r => [r]
  | _ => []

end SpecTec.Xl.Num

namespace SpecTec.Il.Ast
open SpecTec.Util.Source
open SpecTec.Xl

/-! ## Structural equality (`beq_*`) and Real literals (`reals_*`) -/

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

mutual
def reals_iter (u : Iter) : List Float :=
  match u with
  | .Opt => []
  | .List => []
  | .List1 => []
  | .ListN e _ => reals_exp e
termination_by structural u
def reals_typ (u : Typ) : List Float :=
  match u with
  | .mk it _ => reals_typ' it
termination_by structural u
def reals_typ' (u : Typ') : List Float :=
  match u with
  | .VarT _ args => reals_args args
  | .BoolT => []
  | .NumT _ => []
  | .TextT => []
  | .TupT ets => reals_typbinds ets
  | .IterT t iter => reals_typ t ++ reals_iter iter
termination_by structural u
def reals_args (u : List Arg) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_arg x ++ reals_args xs
termination_by structural u
def reals_typbind (u : Ident × Typ) : List Float :=
  match u with
  | (_, x2) => reals_typ x2
termination_by structural u
def reals_typbinds (u : List (Ident × Typ)) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_typbind x ++ reals_typbinds xs
termination_by structural u
def reals_exp (u : Exp) : List Float :=
  match u with
  | .mk it _ note => reals_exp' it ++ reals_typ note
termination_by structural u
def reals_exp' (u : Exp') : List Float :=
  match u with
  | .VarE _ => []
  | .BoolE _ => []
  | .NumE n => SpecTec.Xl.Num.reals_num n
  | .TextE _ => []
  | .UnE _ _ e => reals_exp e
  | .BinE _ _ e1 e2 => reals_exp e1 ++ reals_exp e2
  | .CmpE _ _ e1 e2 => reals_exp e1 ++ reals_exp e2
  | .TupE es => reals_exps es
  | .ProjE e _ => reals_exp e
  | .CaseE _ e _ => reals_exp e
  | .UncaseE e _ => reals_exp e
  | .OptE eo => reals_exp_opt eo
  | .TheE e => reals_exp e
  | .StrE efs _ => reals_expfields efs
  | .DotE e _ => reals_exp e
  | .CompE e1 e2 => reals_exp e1 ++ reals_exp e2
  | .ListE es => reals_exps es
  | .LiftE e => reals_exp e
  | .MemE e1 e2 => reals_exp e1 ++ reals_exp e2
  | .LenE e => reals_exp e
  | .CatE e1 e2 => reals_exp e1 ++ reals_exp e2
  | .IdxE e1 e2 => reals_exp e1 ++ reals_exp e2
  | .SliceE e1 e2 e3 => reals_exp e1 ++ (reals_exp e2 ++ reals_exp e3)
  | .UpdE e1 p e2 => reals_exp e1 ++ (reals_path p ++ reals_exp e2)
  | .ExtE e1 p e2 => reals_exp e1 ++ (reals_path p ++ reals_exp e2)
  | .IfE e1 e2 e3 => reals_exp e1 ++ (reals_exp e2 ++ reals_exp e3)
  | .CallE _ args => reals_args args
  | .IterE e iterexp => reals_exp e ++ reals_iterexp iterexp
  | .CvtE e _ _ => reals_exp e
  | .SubE e t1 t2 => reals_exp e ++ (reals_typ t1 ++ reals_typ t2)
termination_by structural u
def reals_exps (u : List Exp) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_exp x ++ reals_exps xs
termination_by structural u
def reals_exp_opt (u : Option Exp) : List Float :=
  match u with
  | none => []
  | some x => reals_exp x
termination_by structural u
def reals_expfield (u : Atom × Exp) : List Float :=
  match u with
  | (_, x2) => reals_exp x2
termination_by structural u
def reals_expfields (u : List (Atom × Exp)) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_expfield x ++ reals_expfields xs
termination_by structural u
def reals_iterbind (u : Ident × Exp) : List Float :=
  match u with
  | (_, x2) => reals_exp x2
termination_by structural u
def reals_iterbinds (u : List (Ident × Exp)) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_iterbind x ++ reals_iterbinds xs
termination_by structural u
def reals_iterexp (u : Iter × List (Ident × Exp)) : List Float :=
  match u with
  | (x1, x2) => reals_iter x1 ++ reals_iterbinds x2
termination_by structural u
def reals_path (u : Path) : List Float :=
  match u with
  | .mk it _ note => reals_path' it ++ reals_typ note
termination_by structural u
def reals_path' (u : Path') : List Float :=
  match u with
  | .RootP => []
  | .IdxP p e => reals_path p ++ reals_exp e
  | .SliceP p e1 e2 => reals_path p ++ (reals_exp e1 ++ reals_exp e2)
  | .DotP p _ => reals_path p
termination_by structural u
def reals_sym (u : Sym) : List Float :=
  match u with
  | .mk it _ => reals_sym' it
termination_by structural u
def reals_sym' (u : Sym') : List Float :=
  match u with
  | .VarG _ args => reals_args args
  | .NumG _ => []
  | .TextG _ => []
  | .EpsG => []
  | .SeqG gs => reals_syms gs
  | .AltG gs => reals_syms gs
  | .RangeG g1 g2 => reals_sym g1 ++ reals_sym g2
  | .IterG g iterexp => reals_sym g ++ reals_iterexp iterexp
  | .AttrG e g => reals_exp e ++ reals_sym g
termination_by structural u
def reals_syms (u : List Sym) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_sym x ++ reals_syms xs
termination_by structural u
def reals_arg (u : Arg) : List Float :=
  match u with
  | .mk it _ => reals_arg' it
termination_by structural u
def reals_arg' (u : Arg') : List Float :=
  match u with
  | .ExpA e => reals_exp e
  | .TypA t => reals_typ t
  | .DefA _ => []
  | .GramA g => reals_sym g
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

mutual
def reals_param (u : Param) : List Float :=
  match u with
  | .mk it _ => reals_param' it
termination_by structural u
def reals_param' (u : Param') : List Float :=
  match u with
  | .ExpP _ t => reals_typ t
  | .TypP _ => []
  | .DefP _ ps t => reals_params ps ++ reals_typ t
  | .GramP _ ps t => reals_params ps ++ reals_typ t
termination_by structural u
def reals_params (u : List Param) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_param x ++ reals_params xs
termination_by structural u
end

/-! ### Premises -/

mutual
def beq_prem (u v : Prem) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_prem' it it' && at_ == at_'
termination_by structural u
def beq_prem' (u v : Prem') : Bool :=
  match u with
  | .RulePr id args op e => (match v with | .RulePr id' args' op' e' => id == id' && beq_args args args' && SpecTec.Xl.Mixop.beq_mixop op op' && beq_exp e e' | _ => false)
  | .IfPr e => (match v with | .IfPr e' => beq_exp e e' | _ => false)
  | .LetPr qs e1 e2 => (match v with | .LetPr qs' e1' e2' => beq_params qs qs' && beq_exp e1 e1' && beq_exp e2 e2' | _ => false)
  | .ElsePr => (match v with | .ElsePr => true | _ => false)
  | .IterPr pr iterexp => (match v with | .IterPr pr' iterexp' => beq_prem pr pr' && beq_iterexp iterexp iterexp' | _ => false)
  | .NegPr pr => (match v with | .NegPr pr' => beq_prem pr pr' | _ => false)
termination_by structural u
end

mutual
def reals_prem (u : Prem) : List Float :=
  match u with
  | .mk it _ => reals_prem' it
termination_by structural u
def reals_prem' (u : Prem') : List Float :=
  match u with
  | .RulePr _ args _ e => reals_args args ++ reals_exp e
  | .IfPr e => reals_exp e
  | .LetPr qs e1 e2 => reals_params qs ++ (reals_exp e1 ++ reals_exp e2)
  | .ElsePr => []
  | .IterPr pr iterexp => reals_prem pr ++ reals_iterexp iterexp
  | .NegPr pr => reals_prem pr
termination_by structural u
end

/-! ### Hints -/

def beq_hint (u v : Hint) : Bool :=
  match u, v with
  | ⟨hintid, hintexp⟩, ⟨hintid', hintexp'⟩ => hintid == hintid' && hintexp == hintexp'

def reals_hint (u : Hint) : List Float :=
  match u with
  | ⟨_, _⟩ => []   -- hint expressions carry no IL `Num.Real` (see `HintExp`)

def beq_prems (u v : List Prem) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_prem x x' && beq_prems xs xs' | _ => false)
termination_by structural u

def reals_prems (u : List Prem) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_prem x ++ reals_prems xs
termination_by structural u

def beq_typbody (u v : Typ × List Param × List Prem) : Bool :=
  match u, v with
  | (x1, x2, x3), (x1', x2', x3') => beq_typ x1 x1' && beq_params x2 x2' && beq_prems x3 x3'

def reals_typbody (u : Typ × List Param × List Prem) : List Float :=
  match u with
  | (x1, x2, x3) => reals_typ x1 ++ (reals_params x2 ++ reals_prems x3)

def beq_hints (u v : List Hint) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_hint x x' && beq_hints xs xs' | _ => false)
termination_by structural u

def reals_hints (u : List Hint) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_hint x ++ reals_hints xs
termination_by structural u

def beq_typfield (u v : Atom × (Typ × List Param × List Prem) × List Hint) : Bool :=
  match u, v with
  | (x1, x2, x3), (x1', x2', x3') => x1 == x1' && beq_typbody x2 x2' && beq_hints x3 x3'

def reals_typfield (u : Atom × (Typ × List Param × List Prem) × List Hint) : List Float :=
  match u with
  | (_, x2, x3) => reals_typbody x2 ++ reals_hints x3

def beq_typfields (u v : List (Atom × (Typ × List Param × List Prem) × List Hint)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_typfield x x' && beq_typfields xs xs' | _ => false)
termination_by structural u

def reals_typfields (u : List (Atom × (Typ × List Param × List Prem) × List Hint)) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_typfield x ++ reals_typfields xs
termination_by structural u

def beq_typcase (u v : Mixop × (Typ × List Param × List Prem) × List Hint) : Bool :=
  match u, v with
  | (x1, x2, x3), (x1', x2', x3') => SpecTec.Xl.Mixop.beq_mixop x1 x1' && beq_typbody x2 x2' && beq_hints x3 x3'

def reals_typcase (u : Mixop × (Typ × List Param × List Prem) × List Hint) : List Float :=
  match u with
  | (_, x2, x3) => reals_typbody x2 ++ reals_hints x3

def beq_typcases (u v : List (Mixop × (Typ × List Param × List Prem) × List Hint)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_typcase x x' && beq_typcases xs xs' | _ => false)
termination_by structural u

def reals_typcases (u : List (Mixop × (Typ × List Param × List Prem) × List Hint)) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_typcase x ++ reals_typcases xs
termination_by structural u

/-! ### Type definitions -/

def beq_deftyp' (u v : Deftyp') : Bool :=
  match u with
  | .AliasT t => (match v with | .AliasT t' => beq_typ t t' | _ => false)
  | .StructT tfs => (match v with | .StructT tfs' => beq_typfields tfs tfs' | _ => false)
  | .VariantT tcs => (match v with | .VariantT tcs' => beq_typcases tcs tcs' | _ => false)

def reals_deftyp' (u : Deftyp') : List Float :=
  match u with
  | .AliasT t => reals_typ t
  | .StructT tfs => reals_typfields tfs
  | .VariantT tcs => reals_typcases tcs

def beq_deftyp (u v : Deftyp) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_deftyp' it it' && at_ == at_'

def reals_deftyp (u : Deftyp) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_deftyp' it

/-! ### Definitions -/

def beq_inst' (u v : Inst') : Bool :=
  match u with
  | .InstD qs args dt => (match v with | .InstD qs' args' dt' => beq_params qs qs' && beq_args args args' && beq_deftyp dt dt')

def reals_inst' (u : Inst') : List Float :=
  match u with
  | .InstD qs args dt => reals_params qs ++ (reals_args args ++ reals_deftyp dt)

def beq_inst (u v : Inst) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_inst' it it' && at_ == at_'

def reals_inst (u : Inst) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_inst' it

def beq_rule' (u v : Rule') : Bool :=
  match u with
  | .RuleD id qs op e prems => (match v with | .RuleD id' qs' op' e' prems' => id == id' && beq_params qs qs' && SpecTec.Xl.Mixop.beq_mixop op op' && beq_exp e e' && beq_prems prems prems')

def reals_rule' (u : Rule') : List Float :=
  match u with
  | .RuleD _ qs _ e prems => reals_params qs ++ (reals_exp e ++ reals_prems prems)

def beq_rule (u v : Rule) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_rule' it it' && at_ == at_'

def reals_rule (u : Rule) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_rule' it

def beq_clause' (u v : Clause') : Bool :=
  match u with
  | .DefD qs args e prems => (match v with | .DefD qs' args' e' prems' => beq_params qs qs' && beq_args args args' && beq_exp e e' && beq_prems prems prems')

def reals_clause' (u : Clause') : List Float :=
  match u with
  | .DefD qs args e prems => reals_params qs ++ (reals_args args ++ (reals_exp e ++ reals_prems prems))

def beq_clause (u v : Clause) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_clause' it it' && at_ == at_'

def reals_clause (u : Clause) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_clause' it

def beq_prod' (u v : Prod') : Bool :=
  match u with
  | .ProdD qs g e prems => (match v with | .ProdD qs' g' e' prems' => beq_params qs qs' && beq_sym g g' && beq_exp e e' && beq_prems prems prems')

def reals_prod' (u : Prod') : List Float :=
  match u with
  | .ProdD qs g e prems => reals_params qs ++ (reals_sym g ++ (reals_exp e ++ reals_prems prems))

def beq_prod (u v : Prod) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_prod' it it' && at_ == at_'

def reals_prod (u : Prod) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_prod' it

def beq_hintdef' (u v : Hintdef') : Bool :=
  match u with
  | .TypH id hints => (match v with | .TypH id' hints' => id == id' && beq_hints hints hints' | _ => false)
  | .RelH id hints => (match v with | .RelH id' hints' => id == id' && beq_hints hints hints' | _ => false)
  | .DecH id hints => (match v with | .DecH id' hints' => id == id' && beq_hints hints hints' | _ => false)
  | .GramH id hints => (match v with | .GramH id' hints' => id == id' && beq_hints hints hints' | _ => false)
  | .RuleH id1 id2 hints => (match v with | .RuleH id1' id2' hints' => id1 == id1' && id2 == id2' && beq_hints hints hints' | _ => false)

def reals_hintdef' (u : Hintdef') : List Float :=
  match u with
  | .TypH _ hints => reals_hints hints
  | .RelH _ hints => reals_hints hints
  | .DecH _ hints => reals_hints hints
  | .GramH _ hints => reals_hints hints
  | .RuleH _ _ hints => reals_hints hints

def beq_hintdef (u v : Hintdef) : Bool :=
  match u, v with
  | ⟨it, at_⟩, ⟨it', at_'⟩ => beq_hintdef' it it' && at_ == at_'

def reals_hintdef (u : Hintdef) : List Float :=
  match u with
  | ⟨it, _⟩ => reals_hintdef' it

def beq_insts (u v : List Inst) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_inst x x' && beq_insts xs xs' | _ => false)
termination_by structural u

def reals_insts (u : List Inst) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_inst x ++ reals_insts xs
termination_by structural u

def beq_rules (u v : List Rule) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_rule x x' && beq_rules xs xs' | _ => false)
termination_by structural u

def reals_rules (u : List Rule) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_rule x ++ reals_rules xs
termination_by structural u

def beq_clauses (u v : List Clause) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_clause x x' && beq_clauses xs xs' | _ => false)
termination_by structural u

def reals_clauses (u : List Clause) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_clause x ++ reals_clauses xs
termination_by structural u

def beq_prods (u v : List Prod) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_prod x x' && beq_prods xs xs' | _ => false)
termination_by structural u

def reals_prods (u : List Prod) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_prod x ++ reals_prods xs
termination_by structural u

mutual
def beq_def (u v : Def) : Bool :=
  match u, v with
  | .mk it at_, .mk it' at_' => beq_def' it it' && at_ == at_'
termination_by structural u
def beq_def' (u v : Def') : Bool :=
  match u with
  | .TypD id ps insts => (match v with | .TypD id' ps' insts' => id == id' && beq_params ps ps' && beq_insts insts insts' | _ => false)
  | .RelD id ps op t rules => (match v with | .RelD id' ps' op' t' rules' => id == id' && beq_params ps ps' && SpecTec.Xl.Mixop.beq_mixop op op' && beq_typ t t' && beq_rules rules rules' | _ => false)
  | .DecD id ps t clauses => (match v with | .DecD id' ps' t' clauses' => id == id' && beq_params ps ps' && beq_typ t t' && beq_clauses clauses clauses' | _ => false)
  | .GramD id ps t prods => (match v with | .GramD id' ps' t' prods' => id == id' && beq_params ps ps' && beq_typ t t' && beq_prods prods prods' | _ => false)
  | .RecD ds => (match v with | .RecD ds' => beq_defs ds ds' | _ => false)
  | .HintD hd => (match v with | .HintD hd' => beq_hintdef hd hd' | _ => false)
termination_by structural u
def beq_defs (u v : List Def) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_def x x' && beq_defs xs xs' | _ => false)
termination_by structural u
end

mutual
def reals_def (u : Def) : List Float :=
  match u with
  | .mk it _ => reals_def' it
termination_by structural u
def reals_def' (u : Def') : List Float :=
  match u with
  | .TypD _ ps insts => reals_params ps ++ reals_insts insts
  | .RelD _ ps _ t rules => reals_params ps ++ (reals_typ t ++ reals_rules rules)
  | .DecD _ ps t clauses => reals_params ps ++ (reals_typ t ++ reals_clauses clauses)
  | .GramD _ ps t prods => reals_params ps ++ (reals_typ t ++ reals_prods prods)
  | .RecD ds => reals_defs ds
  | .HintD hd => reals_hintdef hd
termination_by structural u
def reals_defs (u : List Def) : List Float :=
  match u with
  | [] => []
  | x :: xs => reals_def x ++ reals_defs xs
termination_by structural u
end

/-- OCaml: `=` on `Il.Ast.script`. -/
abbrev beq_script (u v : Script) : Bool := beq_defs u v
/-- The `Num.Real` literals of a script. -/
abbrev reals_script (u : Script) : List Float := reals_defs u

/-! ## Sanity lemmas

Examples that show that the definitions are transparent (which the derived instances are not). -/

/-- `decide` evaluates `beq_typ` (it fails for the derived instance, stuck at `instBEqTyp.beq_2`). -/
example : beq_typ ⟨.BoolT, default⟩ ⟨.BoolT, default⟩ = true := by decide
example : beq_typ ⟨.BoolT, no_region⟩ ⟨.TextT, no_region⟩ = false := by decide
example : beq_exp ⟨.BoolE true, no_region, ⟨.BoolT, no_region⟩⟩ ⟨.BoolE true, no_region, ⟨.BoolT, no_region⟩⟩ = true := by
  decide
/-- Type notes are compared (unlike `Il.Eq.eq_exp`). -/
example : beq_exp ⟨.BoolE true, no_region, ⟨.BoolT, no_region⟩⟩ ⟨.BoolE true, no_region, ⟨.TextT, no_region⟩⟩ = false := by
  decide
/-- Regions are compared (unlike `Il.Eq.eq_exp`). -/
example : beq_typ ⟨.BoolT, no_region⟩ ⟨.BoolT, region_of_file "a"⟩ = false := by decide
example : SpecTec.Xl.Mixop.beq_mixop (.Seq [.Arg (), .Arg ()] : Mixop) (.Seq [.Arg (), .Arg ()]) = true := by decide
example : SpecTec.Xl.Mixop.beq_mixop (.Seq [.Arg (), .Arg ()] : Mixop) (.Seq [.Arg ()]) = false := by decide

/-- Unfolding equations hold by `rfl` (structural recursion). -/
theorem beq_exp_mk (it it' : Exp') (at_ at_' : Region) (note note' : Typ) :
    beq_exp ⟨it, at_, note⟩ ⟨it', at_', note'⟩ = (beq_exp' it it' && at_ == at_' && beq_typ note note') := rfl
theorem beq_typ_mk (it it' : Typ') (at_ at_' : Region) :
    beq_typ ⟨it, at_⟩ ⟨it', at_'⟩ = (beq_typ' it it' && at_ == at_') := rfl
theorem beq_exps_cons (e e' : Exp) (es es' : List Exp) :
    beq_exps (e :: es) (e' :: es') = (beq_exp e e' && beq_exps es es') := rfl
theorem beq_exps_nil_cons (e' : Exp) (es' : List Exp) : beq_exps [] (e' :: es') = false := rfl
theorem beq_exps_cons_nil (e : Exp) (es : List Exp) : beq_exps (e :: es) [] = false := rfl
theorem beq_iterexp_mk (it it' : Iter) (xes xes' : List (Ident × Exp)) :
    beq_iterexp (it, xes) (it', xes') = (beq_iter it it' && beq_iterbinds xes xes') := rfl

/-- Equal lists have equal lengths (the list helpers are `List.beq`). -/
theorem beq_exps_length : ∀ (es es' : List Exp), beq_exps es es' = true → es.length = es'.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [beq_exps] at h
  | _ :: _, [], h => by simp [beq_exps] at h
  | _ :: es, _ :: es', h => by
    simp only [beq_exps, Bool.and_eq_true] at h
    simp [beq_exps_length es es' h.2]

/-- Regions and notes are compared: this is OCaml's `=`, not `Il.Eq`. -/
theorem beq_exp_region (it it' : Exp') (at_ at_' : Region) (note note' : Typ)
    (h : beq_exp ⟨it, at_, note⟩ ⟨it', at_', note'⟩ = true) : at_ = at_' := by
  simp only [beq_exp, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- Different constructors are never equal. -/
theorem beq_exp'_ctor (e : Exp) (b : Bool) : beq_exp' (.TheE e) (.BoolE b) = false := rfl

/-- A `Real` literal is found by `reals_*`, also inside a type note. -/
example (r : Float) (t : Typ) : reals_exp ⟨.NumE (.Real r), no_region, t⟩ = r :: reals_typ t := rfl

end SpecTec.Il.Ast

/-! ## `BEq` instances (OCaml's polymorphic `=`) -/

namespace SpecTec.Il.Ast
instance : BEq Iter := ⟨beq_iter⟩
instance : BEq Typ := ⟨beq_typ⟩
instance : BEq Typ' := ⟨beq_typ'⟩
instance : BEq Exp := ⟨beq_exp⟩
instance : BEq Exp' := ⟨beq_exp'⟩
instance : BEq Path := ⟨beq_path⟩
instance : BEq Path' := ⟨beq_path'⟩
instance : BEq Sym := ⟨beq_sym⟩
instance : BEq Sym' := ⟨beq_sym'⟩
instance : BEq Arg := ⟨beq_arg⟩
instance : BEq Arg' := ⟨beq_arg'⟩
instance : BEq Param := ⟨beq_param⟩
instance : BEq Param' := ⟨beq_param'⟩
instance : BEq Prem := ⟨beq_prem⟩
instance : BEq Prem' := ⟨beq_prem'⟩
instance : BEq Hint := ⟨beq_hint⟩
instance : BEq Deftyp' := ⟨beq_deftyp'⟩
instance : BEq Inst' := ⟨beq_inst'⟩
instance : BEq Rule' := ⟨beq_rule'⟩
instance : BEq Clause' := ⟨beq_clause'⟩
instance : BEq Prod' := ⟨beq_prod'⟩
instance : BEq Hintdef' := ⟨beq_hintdef'⟩
instance : BEq Def := ⟨beq_def⟩
instance : BEq Def' := ⟨beq_def'⟩
end SpecTec.Il.Ast
