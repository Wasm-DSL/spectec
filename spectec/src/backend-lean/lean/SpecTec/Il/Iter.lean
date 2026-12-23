/-
Port of `spectec/src/il/iter.ml` (the visitor functor of the IL: `Iter.Arg`, `Iter.Skip`, `Iter.Make`).

Every OCaml definition is ported (clause order and visiting order kept); sanity lemmas at the end.
Clients in the OCaml: `frontend/elab.ml` (quantifier inference: the order of the inferred binders is the visiting
order), `middlend/{elsesimp,uncaseremoval,deftorel}.ml`, `backend-lean/whole_file_analyses.ml`.

Design (representation choices; behaviour and effect order are the OCaml ones):
* `module type Arg` (with its abstract `type scope`) is the structure `Arg m σ`: a record of MONADIC hooks
  (`Exp → m Unit`, `Ident → Typ → m σ`, …) in an arbitrary monad `m`, `σ` being the scope type.  The OCaml hooks
  mutate refs captured by the first-class module; here the monad `m` (`ResultS τ`, `StateM τ`, …) carries that
  state.  `module Skip` is `Skip m : Arg m Unit` (all hooks `pure ()`); a client that overrides the scope type
  (OCaml: `include Skip` followed by a new `type scope`) uses `Skip.scoped`.
* `module Make(X : Arg)` is "all functions take the visitor `X` as first argument": `exp X e`, `typ X t`, …  The
  functions are generic in `[Monad m] [MonadExcept Exn m]`; the only exception raised by the traversal is
  `assert false` of `iter (ListN _)` (iter.ml:100, reachable only through an `IterT (_, ListN _)` in a visited type).
* Visit order: node hook first (`visit_typ`, `visit_exp`, …), then the children strictly left to right.  Notes
  (`exp.note`, `path.note`) are never visited.  `param` has no node hook; `inst`, `rule`, `clause`, `prod`, `hintdef`
  have none either; `def` has `visit_def`.
* OCaml's `iterexp : 'a. ('a -> unit) -> 'a -> _ -> unit` (polymorphic in the body) is split into three non-recursive
  / structurally recursive pieces so that the traversal stays structural:
    `iterexp_enter`  (the scopes are entered; OCaml `old_scopes = List.map …`),
    <body>           (the caller visits the body: `exp X e1` / `sym X g1` / `prem X pr1`),
    `iterexp_exit`   (binder ids, then scopes left in reverse order),
    `iterexp_tail`   (the `ListN` length expression and the domain expressions);
  `iterexp X f body ie` is the OCaml function for clients (after the knot, with `exp X` as its expression visitor).
* `typ ?quants ?prems t` visits `params quants; list prem prems` at the END of a `TupT` (only).  `params` and `prem`
  are not in the strongly connected component of `typ` in the Lean AST, so the knot function `typ_k k t` takes the
  continuation `k : m Unit` that does this (= `params X quants *> prems X prems`); `typ X t` is `typ_k X (pure ())`
  and `typ_qp X quants prems t` is the OCaml `typ ~quants ~prems t`.  `k` is only used by the clause `TupT []` (the
  clause `TupT ((x, t)::xts)` of the OCaml recurses on the freshly built tail `TupT xts $ t.at`, which is the
  structural helper `typ_tup`), and it is dropped by every other clause (OCaml: quants/prems are not passed to
  `VarT`, `IterT` components … : they are silently lost for any non-`TupT` field / case type).
* Names: `def` is a Lean keyword (`def_`), the structure `Arg` shadows `SpecTec.Il.Ast.Arg` inside this namespace
  (the IL argument type is written `Ast.Arg`).
* `bool`, `num`, `text`, `unop`, `binop`, `cmpop`, `dots`, `numtyp`, `optyp` are no-ops (`pure ()`); `num (`Nat (Z.of_int n))` of `NumG`
  builds a value that is ignored.
* Lists of AST nodes inside `exp` / `sym` are traversed with `xs.attach.forM (fun ⟨x, _⟩ => …)` so that well-founded recursion sees `x ∈ xs` (see
  `Il/Walk.lean`).
-/
import SpecTec.Util.Source
import SpecTec.Util.Error
import SpecTec.Util.Wf
import SpecTec.Xl.Num
import SpecTec.Il.AstBEq

namespace SpecTec.Il.Iter
open SpecTec.Util.Source
open SpecTec.Util.Error
open SpecTec.Il

/-- OCaml: `module type Arg` (iter.ml:6-32): the hooks of a visitor, monadic in `m`; `σ` is `type scope`. -/
structure Arg (m : Type → Type) (σ : Type) where
  visit_atom : Ast.Atom → m Unit
  visit_mixop : Ast.Mixop → m Unit
  visit_typid : Ast.Ident → m Unit
  visit_relid : Ast.Ident → m Unit
  visit_ruleid : Ast.Ident → m Unit
  visit_varid : Ast.Ident → m Unit
  visit_defid : Ast.Ident → m Unit
  visit_gramid : Ast.Ident → m Unit

  visit_typ : Ast.Typ → m Unit
  visit_deftyp : Ast.Deftyp → m Unit
  visit_exp : Ast.Exp → m Unit
  visit_arg : Ast.Arg → m Unit
  visit_path : Ast.Path → m Unit
  visit_sym : Ast.Sym → m Unit
  visit_prem : Ast.Prem → m Unit
  visit_def : Ast.Def → m Unit

  visit_hint : Ast.Hint → m Unit

  scope_enter : Ast.Ident → Ast.Typ → m σ
  scope_exit : Ast.Ident → σ → m Unit

/-- OCaml: `module Skip` (iter.ml:34-60), generalised to any scope type: all hooks do nothing (`pure ()`);
`scope_enter` / `scope_exit` are the given ones.  A client overrides hooks with `{ Skip.scoped enter exit with
visit_exp := … }`. (OCaml: `include Skip` and a new `type scope = …` with new `scope_enter` / `scope_exit`.) -/
def Skip.scoped {m : Type → Type} [Pure m] {σ : Type} (scope_enter : Ast.Ident → Ast.Typ → m σ)
    (scope_exit : Ast.Ident → σ → m Unit) : Arg m σ where
  visit_atom _ := pure ()
  visit_mixop _ := pure ()
  visit_typid _ := pure ()
  visit_relid _ := pure ()
  visit_ruleid _ := pure ()
  visit_varid _ := pure ()
  visit_defid _ := pure ()
  visit_gramid _ := pure ()
  visit_typ _ := pure ()
  visit_deftyp _ := pure ()
  visit_exp _ := pure ()
  visit_arg _ := pure ()
  visit_path _ := pure ()
  visit_sym _ := pure ()
  visit_prem _ := pure ()
  visit_def _ := pure ()
  visit_hint _ := pure ()
  scope_enter := scope_enter
  scope_exit := scope_exit

/-- OCaml: `module Skip` (iter.ml:34-60): `type scope = unit`, every hook does nothing. -/
def Skip (m : Type → Type) [Pure m] : Arg m Unit :=
  Skip.scoped (fun _ _ => pure ()) (fun _ _ => pure ())

/-! ## `module Make(X : Arg)` -/

section Make
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {σ : Type} (X : Arg m σ)

-- OCaml: `let opt = Option.iter`, `let list = List.iter`, `let pair f1 f2 (x1, x2) = f1 x1; f2 x2`
-- (used inline below: `match`, `List.forM` / `attach.forM`, sequencing).

/-! ### Identifiers, operators, literals -/

/-- OCaml: `let bool _b = ()`. -/
def bool (_b : Bool) : m Unit := pure ()
/-- OCaml: `let num _n = ()`. -/
def num {α : Type} (_n : α) : m Unit := pure ()
/-- OCaml: `let text _s = ()`. -/
def text (_s : String) : m Unit := pure ()

/-- OCaml: `let atom at = visit_atom at`. -/
def atom (at_ : Ast.Atom) : m Unit := X.visit_atom at_
/-- OCaml: `let mixop at = visit_mixop at`. -/
def mixop (op : Ast.Mixop) : m Unit := X.visit_mixop op
/-- OCaml: `let typid x = visit_typid x`. -/
def typid (x : Ast.Ident) : m Unit := X.visit_typid x
/-- OCaml: `let relid x = visit_relid x`. -/
def relid (x : Ast.Ident) : m Unit := X.visit_relid x
/-- OCaml: `let ruleid x = visit_ruleid x`. -/
def ruleid (x : Ast.Ident) : m Unit := X.visit_ruleid x
/-- OCaml: `let varid x = visit_varid x`. -/
def varid (x : Ast.Ident) : m Unit := X.visit_varid x
/-- OCaml: `let defid x = visit_defid x`. -/
def defid (x : Ast.Ident) : m Unit := X.visit_defid x
/-- OCaml: `let gramid x = visit_gramid x`. -/
def gramid (x : Ast.Ident) : m Unit := X.visit_gramid x

/-- OCaml: `let unop _op = ()`. -/
def unop (_op : Ast.Unop) : m Unit := pure ()
/-- OCaml: `let binop _op = ()`. -/
def binop (_op : Ast.Binop) : m Unit := pure ()
/-- OCaml: `let cmpop _op = ()`. -/
def cmpop (_op : Ast.Cmpop) : m Unit := pure ()

/-- OCaml: `and dots _ = ()`. -/
def dots {α : Type} (_ : α) : m Unit := pure ()
/-- OCaml: `and numtyp _nt = ()`. -/
def numtyp (_nt : Ast.Numtyp) : m Unit := pure ()
/-- OCaml: `and optyp = function #Bool.typ -> () | #Num.typ as nt -> numtyp nt`. -/
def optyp : Ast.Optyp → m Unit
  | .bool _ => pure ()
  | .num nt => numtyp nt

/-- OCaml: `let hint h = visit_hint h`. -/
def hint (h : Ast.Hint) : m Unit := X.visit_hint h
/-- OCaml: `let hints = list hint`. -/
def hints (hs : List Ast.Hint) : m Unit := hs.forM (fun h => hint X h)

/-! ### Iterations -/

/-- OCaml: `iter` (iter.ml:96-100). `ListN` is `assert false` (iter.ml:100, column 15). -/
def iter : Ast.Iter → m Unit
  | .Opt | .List | .List1 => pure ()
  | .ListN _ _ => assert_false "src/il/iter.ml:100:15"

/-- OCaml: the first half of `iterexp` (iter.ml:102-110): the binders `xts` = the `ListN` index (typed `nat`, at the
region of the index) followed by the `(x, e.note)` of the domain, and the scopes entered for them (in list order). -/
def iterexp_enter : Ast.Iterexp → m (List (Ast.Ident × Ast.Typ) × List σ)
  | (it, xes) => do
    let xts1 : List (Ast.Ident × Ast.Typ) :=
      match it with
      | .ListN _ (some x) => [(x, ⟨.NumT .NatT, x.at_⟩)]
      | _ => []
    let xts := xts1 ++ xes.map (fun xe => (xe.1, xe.2.note))
    let old_scopes ← xts.mapM (fun xt => X.scope_enter xt.1 xt.2)
    pure (xts, old_scopes)

/-- OCaml: the middle of `iterexp` (iter.ml:112-115), after the body: the index id, the binder ids, then the scopes
left in reverse order (`List.iter2` over the reversed lists; both have the length of `xts`). -/
def iterexp_exit (ie : Ast.Iterexp) (xts : List (Ast.Ident × Ast.Typ)) (old_scopes : List σ) : m Unit := do
  match ie.1 with
  | .ListN _ (some x) => varid X x
  | _ => pure ()
  ie.2.forM (fun xe => varid X xe.1)
  (xts.reverse.zip old_scopes.reverse).forM (fun p => X.scope_exit p.1.1 p.2)

/-! ### Types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual

/-- OCaml: `typ ?quants ?prems t` (iter.ml:127-137), the knot version: `k` is `params quants; list prem prems`, run at
the end of a `TupT` (see the header); the plain `typ t` is `k = pure ()`. -/
def typ_k (k : m Unit) (t : Ast.Typ) : m Unit := do
    X.visit_typ t
    match t with
    | ⟨.VarT x as_, _⟩ => do
      typid X x
      args as_
    | ⟨.BoolT, _⟩ => pure ()
    | ⟨.TextT, _⟩ => pure ()
    | ⟨.NumT _, _⟩ => pure ()
    | ⟨.TupT xts, _⟩ => typ_tup k xts
    | ⟨.IterT t1 it, _⟩ => do
      typ_k (pure ()) t1
      iter it
termination_by sizeOf t

/-- The clauses `TupT []` / `TupT ((x, t)::xts)` of `typ` (no OCaml counterpart as a function: OCaml recurses on the
fresh tuple `TupT xts $ t.at`, whose `visit_typ` is called here before the recursive call). -/
def typ_tup (k : m Unit) : List (Ast.Ident × Ast.Typ) → m Unit
  | [] => k
  | (x, t) :: xts => do
    typ_k (pure ()) t
    let scope ← X.scope_enter x t
    varid X x
    X.visit_typ ⟨.TupT xts, t.at_⟩
    typ_tup k xts
    X.scope_exit x scope
termination_by xts => sizeOf xts

/-- OCaml: `exp` (iter.ml:152-184). -/
def exp (e : Ast.Exp) : m Unit := do
    X.visit_exp e
    match e with
    | ⟨.VarE x, _, _⟩ => varid X x
    | ⟨.BoolE b, _, _⟩ => bool b
    | ⟨.NumE n, _, _⟩ => num n
    | ⟨.TextE s, _, _⟩ => text s
    | ⟨.UnE op ot e1, _, _⟩ => do
      unop op
      optyp ot
      exp e1
    | ⟨.BinE op ot e1 e2, _, _⟩ => do
      binop op
      optyp ot
      exp e1
      exp e2
    | ⟨.CmpE op ot e1 e2, _, _⟩ => do
      cmpop op
      optyp ot
      exp e1
      exp e2
    | ⟨.TupE es, _, _⟩ => es.attach.forM (fun ⟨e1, _⟩ => exp e1)
    | ⟨.ListE es, _, _⟩ => es.attach.forM (fun ⟨e1, _⟩ => exp e1)
    | ⟨.ProjE e1 _, _, _⟩ => exp e1
    | ⟨.TheE e1, _, _⟩ => exp e1
    | ⟨.LiftE e1, _, _⟩ => exp e1
    | ⟨.LenE e1, _, _⟩ => exp e1
    | ⟨.CaseE op e1 _, _, _⟩ => do
      mixop X op
      exp e1
    | ⟨.UncaseE e1 op, _, _⟩ => do
      exp e1
      mixop X op
    | ⟨.OptE eo, _, _⟩ =>
      match eo with
      | none => pure ()
      | some e1 => exp e1
    | ⟨.StrE efs _, _, _⟩ => efs.attach.forM (fun ⟨ef, _⟩ => do
        -- OCaml: `expfield (at, e) = atom at; exp e`
        atom X ef.1
        exp ef.2)
    | ⟨.DotE e1 at_, _, _⟩ => do
      exp e1
      atom X at_
    | ⟨.CompE e1 e2, _, _⟩ => do
      exp e1
      exp e2
    | ⟨.MemE e1 e2, _, _⟩ => do
      exp e1
      exp e2
    | ⟨.CatE e1 e2, _, _⟩ => do
      exp e1
      exp e2
    | ⟨.IdxE e1 e2, _, _⟩ => do
      exp e1
      exp e2
    | ⟨.SliceE e1 e2 e3, _, _⟩ => do
      exp e1
      exp e2
      exp e3
    | ⟨.IfE e1 e2 e3, _, _⟩ => do
      exp e1
      exp e2
      exp e3
    | ⟨.UpdE e1 p e2, _, _⟩ => do
      exp e1
      path p
      exp e2
    | ⟨.ExtE e1 p e2, _, _⟩ => do
      exp e1
      path p
      exp e2
    | ⟨.CallE x as_, _, _⟩ => do
      defid X x
      args as_
    | ⟨.IterE e1 ie, _, _⟩ => do
      -- OCaml: `iterexp exp e1 it`
      let (xts, old_scopes) ← iterexp_enter X ie
      exp e1
      iterexp_exit X ie xts old_scopes
      iterexp_tail ie
    | ⟨.CvtE e1 nt1 nt2, _, _⟩ => do
      exp e1
      numtyp nt1
      numtyp nt2
    | ⟨.SubE e1 t1 t2, _, _⟩ => do
      exp e1
      typ_k (pure ()) t1
      typ_k (pure ()) t2
termination_by sizeOf e

/-- OCaml: the part of `iterexp` after the scopes are left (iter.ml:116): `opt exp eo; list (pair ignore exp) xes`
(no OCaml counterpart as a function; it needs `exp`, hence lives in the knot). -/
def iterexp_tail : Ast.Iterexp → m Unit
  | (it, xes) => do
    match it with
    | .ListN e _ => exp e
    | _ => pure ()
    xes.attach.forM (fun ⟨xe, _⟩ => exp xe.2)
termination_by ie => sizeOf ie

/-- OCaml: `path` (iter.ml:186-192). -/
def path (p : Ast.Path) : m Unit := do
    X.visit_path p
    match p with
    | ⟨.RootP, _, _⟩ => pure ()
    | ⟨.IdxP p1 e, _, _⟩ => do
      path p1
      exp e
    | ⟨.SliceP p1 e1 e2, _, _⟩ => do
      path p1
      exp e1
      exp e2
    | ⟨.DotP p1 at_, _, _⟩ => do
      path p1
      atom X at_
termination_by sizeOf p

/-- OCaml: `sym` (iter.ml:197-206). -/
def sym (g : Ast.Sym) : m Unit := do
    X.visit_sym g
    match g with
    | ⟨.VarG x as_, _⟩ => do
      gramid X x
      args as_
    | ⟨.NumG n, _⟩ => num n
    | ⟨.TextG s, _⟩ => text s
    | ⟨.EpsG, _⟩ => pure ()
    | ⟨.SeqG gs, _⟩ => gs.attach.forM (fun ⟨g1, _⟩ => sym g1)
    | ⟨.AltG gs, _⟩ => gs.attach.forM (fun ⟨g1, _⟩ => sym g1)
    | ⟨.RangeG g1 g2, _⟩ => do
      sym g1
      sym g2
    | ⟨.IterG g1 ie, _⟩ => do
      -- OCaml: `iterexp sym g1 it`
      let (xts, old_scopes) ← iterexp_enter X ie
      sym g1
      iterexp_exit X ie xts old_scopes
      iterexp_tail ie
    | ⟨.AttrG e g1, _⟩ => do
      exp e
      sym g1
termination_by sizeOf g

/-- OCaml: `arg` (iter.ml:236-242). -/
def arg (a : Ast.Arg) : m Unit := do
    X.visit_arg a
    match a with
    | ⟨.ExpA e, _⟩ => exp e
    | ⟨.TypA t, _⟩ => typ_k (pure ()) t
    | ⟨.DefA x, _⟩ => defid X x
    | ⟨.GramA g, _⟩ => sym g
termination_by sizeOf a

/-- OCaml: `args as_ = list arg as_` (iter.ml:252). -/
def args : List Ast.Arg → m Unit
  | [] => pure ()
  | a :: as_ => do
    arg a
    args as_
termination_by as_ => sizeOf as_

end

/-- OCaml: `typ` with the default `?quants = []` and `?prems = []`. -/
def typ (t : Ast.Typ) : m Unit := typ_k X (pure ()) t

/-- OCaml: `iterexp f body (it, xes)` (iter.ml:102-116), for a body visited by `f`: enter the scopes, visit the body,
visit the binder ids, leave the scopes, visit the `ListN` length and the domain expressions. -/
def iterexp {α : Type} (f : α → m Unit) (body : α) (ie : Ast.Iterexp) : m Unit := do
  let (xts, old_scopes) ← iterexp_enter X ie
  f body
  iterexp_exit X ie xts old_scopes
  iterexp_tail X ie

/-- OCaml: `expfield (at, e) = atom at; exp e` (inlined in `exp` above). -/
def expfield (ef : Ast.Atom × Ast.Exp) : m Unit := do
  atom X ef.1
  exp X ef.2

/-! ### Parameters and premises -/

mutual

/-- OCaml: `param` (iter.ml:244-249). No node hook. -/
def param : Ast.Param → m Unit
  | ⟨.ExpP x t, _⟩ => do
    varid X x
    typ X t
  | ⟨.TypP x, _⟩ => typid X x
  | ⟨.DefP x ps t, _⟩ => do
    defid X x
    params ps
    typ X t
  | ⟨.GramP x ps t, _⟩ => do
    gramid X x
    params ps
    typ X t
termination_by p => sizeOf p

/-- OCaml: `params ps = list param ps` (iter.ml:253). -/
def params : List Ast.Param → m Unit
  | [] => pure ()
  | p :: ps => do
    param p
    params ps
termination_by ps => sizeOf ps

end

mutual

/-- OCaml: `prem` (iter.ml:211-218). -/
def prem (pr : Ast.Prem) : m Unit := do
    X.visit_prem pr
    match pr with
    | ⟨.RulePr x as_ op e, _⟩ => do
      relid X x
      args X as_
      mixop X op
      exp X e
    | ⟨.IfPr e, _⟩ => exp X e
    | ⟨.ElsePr, _⟩ => pure ()
    | ⟨.IterPr pr1 ie, _⟩ => do
      -- OCaml: `iterexp prem pr1 it`
      let (xts, old_scopes) ← iterexp_enter X ie
      prem pr1
      iterexp_exit X ie xts old_scopes
      iterexp_tail X ie
    | ⟨.LetPr qs e1 e2, _⟩ => do
      params X qs
      exp X e1
      exp X e2
    | ⟨.NegPr pr1, _⟩ => prem pr1
termination_by sizeOf pr

end

/-- OCaml: `prems prs = list prem prs` (iter.ml:220). -/
def prems : List Ast.Prem → m Unit
  | [] => pure ()
  | pr :: prs => do
    prem X pr
    prems prs
termination_by prs => sizeOf prs

/-! ### Types (continued): fields, cases, type definitions -/

/-- OCaml: `typ ~quants ~prems t`: at the end of a `TupT`, `params quants; list prem prems`. -/
def typ_qp (quants : List Ast.Quant) (prems_ : List Ast.Prem) (t : Ast.Typ) : m Unit :=
  typ_k X (do params X quants; prems X prems_) t

/-- OCaml: `typfield` (iter.ml:140-141). -/
def typfield : Ast.Typfield → m Unit
  | (at_, (t, quants, prems_), hs) => do
    atom X at_
    typ_qp X quants prems_ t
    hints X hs

/-- OCaml: `typcase` (iter.ml:142-143). -/
def typcase : Ast.Typcase → m Unit
  | (op, (t, quants, prems_), hs) => do
    mixop X op
    typ_qp X quants prems_ t
    hints X hs

/-- OCaml: `deftyp` (iter.ml:145-151). -/
def deftyp : Ast.Deftyp → m Unit
  | t => do
    X.visit_deftyp t
    match t.it with
    | .AliasT t1 => typ X t1
    | .StructT tfs => tfs.forM (fun tf => typfield X tf)
    | .VariantT tcs => tcs.forM (fun tc => typcase X tc)

/-! ### Definitions -/

/-- OCaml: `hintdef` (iter.ml:256-262). No node hook. -/
def hintdef (d : Ast.Hintdef) : m Unit :=
  match d.it with
  | .TypH x hs => do typid X x; hints X hs
  | .RelH x hs => do relid X x; hints X hs
  | .DecH x hs => do defid X x; hints X hs
  | .GramH x hs => do gramid X x; hints X hs
  | .RuleH x _ hs => do relid X x; hints X hs

/-- OCaml: `inst` (iter.ml:264-266). -/
def inst (i : Ast.Inst) : m Unit :=
  match i.it with
  | .InstD qs as_ dt => do
    params X qs
    args X as_
    deftyp X dt

/-- OCaml: `rule` (iter.ml:268-270). -/
def rule (r : Ast.Rule) : m Unit :=
  match r.it with
  | .RuleD x qs op e prs => do
    ruleid X x
    params X qs
    mixop X op
    exp X e
    prems X prs

/-- OCaml: `clause` (iter.ml:272-274). -/
def clause (c : Ast.Clause) : m Unit :=
  match c.it with
  | .DefD qs as_ e prs => do
    params X qs
    args X as_
    exp X e
    prems X prs

/-- OCaml: `prod` (iter.ml:276-278). -/
def prod (p : Ast.Prod) : m Unit :=
  match p.it with
  | .ProdD qs g e prs => do
    params X qs
    sym X g
    exp X e
    prems X prs

/-- OCaml: `def` (iter.ml:280-288): `visit_def` first (`def` is a Lean keyword: `def_`). -/
def def_ (d : Ast.Def) : m Unit := do
    X.visit_def d
    match d with
    | ⟨.TypD x ps insts, _⟩ => do
      typid X x
      params X ps
      insts.forM (fun i => inst X i)
    | ⟨.RelD x ps op t rules, _⟩ => do
      relid X x
      params X ps
      mixop X op
      typ X t
      rules.forM (fun r => rule X r)
    | ⟨.DecD x ps t clauses, _⟩ => do
      defid X x
      params X ps
      typ X t
      clauses.forM (fun c => clause X c)
    | ⟨.GramD x ps t prods, _⟩ => do
      gramid X x
      params X ps
      typ X t
      prods.forM (fun p => prod X p)
    | ⟨.RecD ds, _⟩ => ds.attach.forM (fun ⟨d1, _⟩ => def_ d1)
    | ⟨.HintD hd, _⟩ => hintdef X hd
termination_by sizeOf d

end Make

/-! ## Sanity lemmas (no OCaml counterpart) -/

section Sanity
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {σ : Type} (X : Arg m σ)

/-- `iter` of `?`, `*`, `+` visits nothing. -/
theorem iter_Opt : iter (m := m) .Opt = pure () := rfl
theorem iter_List : iter (m := m) .List = pure () := rfl
theorem iter_List1 : iter (m := m) .List1 = pure () := rfl

/-- `iter (ListN _)` is the `assert false` of iter.ml:100, whatever the visitor. -/
theorem iter_ListN (e : Ast.Exp) (xo : Option Ast.Ident) :
    iter (m := m) (.ListN e xo) = throw (Exn.assert_failure "src/il/iter.ml:100:15") := rfl

/-- The node hook of a variable expression is called first, then `visit_varid`; notes are not visited. -/
theorem exp_VarE (x : Ast.Ident) (at_ : Region) (note : Ast.Typ) :
    exp X ⟨.VarE x, at_, note⟩ = (X.visit_exp ⟨.VarE x, at_, note⟩ >>= fun _ => X.visit_varid x) := by
  rw [exp]; rfl

/-- Pre-order, left to right: `BinE` visits the node, the operator, the two operands in this order. -/
theorem exp_BinE [LawfulMonad m] (op : Ast.Binop) (ot : Ast.Optyp) (e1 e2 : Ast.Exp) (at_ : Region)
    (note : Ast.Typ) :
    exp X ⟨.BinE op ot e1 e2, at_, note⟩ =
      (X.visit_exp ⟨.BinE op ot e1 e2, at_, note⟩ >>= fun _ => exp X e1 >>= fun _ => exp X e2) := by
  rw [exp]
  cases ot <;> simp [binop, optyp, numtyp]

/-- The quants / prems of a `typfield` / `typcase` are visited at the end of a `TupT`, after the node hook
(`TupT []`: `params quants; list prem prems`). -/
theorem typ_qp_TupT_nil (qs : List Ast.Quant) (ps : List Ast.Prem) (at_ : Region) :
    typ_qp X qs ps ⟨.TupT [], at_⟩ =
      (X.visit_typ ⟨.TupT [], at_⟩ >>= fun _ => params X qs >>= fun _ => prems X ps) := by
  unfold typ_qp; rw [typ_k, typ_tup]

/-- ... and silently DROPPED for every other type (here `bool`): iter.ml:125-138. -/
theorem typ_qp_BoolT (qs : List Ast.Quant) (ps : List Ast.Prem) (at_ : Region) :
    typ_qp X qs ps ⟨.BoolT, at_⟩ = (X.visit_typ ⟨.BoolT, at_⟩ >>= fun _ => pure ()) := by
  unfold typ_qp; rw [typ_k]

/-- A type with a definite iteration `t^e` fails (after visiting `t`): `Il.Valid` forbids it, the visitor does not. -/
theorem typ_IterT_ListN (t : Ast.Typ) (e : Ast.Exp) (xo : Option Ast.Ident) (at_ : Region) :
    typ X ⟨.IterT t (.ListN e xo), at_⟩ =
      (X.visit_typ ⟨.IterT t (.ListN e xo), at_⟩ >>= fun _ => typ X t >>= fun _ =>
        throw (Exn.assert_failure "src/il/iter.ml:100:15")) := by
  unfold typ; rw [typ_k]; rfl

/-- A one-component tuple `(x : t)`: the component type, then the scope of `x` is entered and `x` visited, then
`visit_typ` sees the SYNTHESISED empty tail `TupT [] $ t.at` (the region of the component, not of the tuple), then the
quants / prems, and the scope is left last (iter.ml:131-137). -/
theorem typ_qp_TupT_single [LawfulMonad m] (qs : List Ast.Quant) (ps : List Ast.Prem) (x : Ast.Ident) (t : Ast.Typ)
    (at_ : Region) :
    typ_qp X qs ps ⟨.TupT [(x, t)], at_⟩ =
      (do X.visit_typ ⟨.TupT [(x, t)], at_⟩
          typ X t
          let s ← X.scope_enter x t
          X.visit_varid x
          X.visit_typ ⟨.TupT [], t.at_⟩
          params X qs
          prems X ps
          X.scope_exit x s) := by
  unfold typ_qp typ; rw [typ_k, typ_tup, typ_tup]; simp [varid]

end Sanity

end SpecTec.Il.Iter
