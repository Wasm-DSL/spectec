/-
Port of `spectec/src/il/walk.ml` (generic IL transformer and collector, used by most middle-end passes and by the
Lean / Rocq / Isabelle backends).

Every OCaml definition is ported (clause order kept); sanity lemmas at the end. The Lean backend uses
`base_transformer`, `transform_exp`, `transform_prem` and the collectors.

Design (all deviations are representation choices; behaviour and effect order are the OCaml ones):
* `transformer` becomes `Transformer m`, a record of MONADIC hooks (`Exp → m Exp`, `id → m id`, ...) plus the flag
  `transform_types_of_exp`.  Pure clients use `m := Id` (`Id.run (transform_exp t e)`), effectful clients (patSimp,
  totalize, improveids) an effect monad of their own (`ResultS σ`, ...).  The traversal sequences the effects EXACTLY
  in OCaml's order: constructor / tuple / record arguments right to left, `List.map` left to right, then (for
  `exp` and `path`) the note, then the node hook on the REBUILT node.  Each clause says which child is first.
* `'a collector` becomes `Collector m α` with monadic hooks `Exp → m (α × Bool)`; `default` and `compose` stay
  pure.  Pure clients use `m := Id`.  The children are computed EAGERLY and BEFORE the node's own hook, also when
  the hook answers `continue = false` (walk.ml:263-286), `a $@ b $@ c` is `compose (compose a b) c` evaluated right
  to left, `compose_list` is `List.fold_right` (last element first).  Results are therefore identical for pure
  hooks, and the hook-call order is the OCaml one for effectful ones.
* The functions are generic in `[Monad m]` only. Lists are traversed with `xs.attach.mapM (fun ⟨x, _⟩ => ...)`
  (not plain `xs.mapM`): Lean's `wf_preprocess` rule for `List.mapM` does not fire for a generic monad variable
  (the `LawfulMonad m` instance is not found under the pre-definition binders), so the membership proof that
  well-founded recursion needs is supplied by `attach`. The port's monads (`Result`, `ResultS σ`, `PartialM`, ...)
  are `Except` / `ExceptT` / `StateT` stacks; only the sanity lemmas need `[LawfulMonad m]`.
* Helper functions with a prime (`transform_exp'`, `collect_exp'`, ...) are the `match e.it with ...` of the OCaml
  `let it = match ... in` (no OCaml counterpart): `transform_exp ⟨it, at_, note⟩` = hook after `transform_exp' it`
  and the note.  Lean needs definition before use, so the OCaml `let rec ... and ...` chain is split into the
  strongly connected components of `Il/Ast.lean`: {iter, typ, exp, path, sym, arg}, then param, prem, then the
  non-recursive deftyp / clause / rule / inst / prod, then def.
* NOT PORTED: `let id = Fun.id` (the unused-by-Lean identity; base hooks are `pure`).
-/
import SpecTec.Il.AstBEq
import SpecTec.Util.Wf

namespace SpecTec.Il.Walk
open SpecTec.Util.Source
open SpecTec.Il.Ast

/-! ## Base traversal -/

/-- OCaml: `type transformer` (walk.ml:23-40), with monadic hooks. -/
structure Transformer (m : Type → Type) where
  transform_exp : Exp → m Exp
  transform_prem : Prem → m Prem
  transform_iterexp : Iterexp → m Iterexp
  transform_typ : Typ → m Typ
  transform_arg : Arg → m Arg
  transform_path : Path → m Path
  -- IDs
  transform_var_id : Ident → m Ident
  transform_typ_id : Ident → m Ident
  transform_rel_id : Ident → m Ident
  transform_def_id : Ident → m Ident
  transform_gram_id : Ident → m Ident
  -- Adjusting traversal
  transform_types_of_exp : Bool

/-- OCaml: `let op_id = fun x -> Some x` (walk.ml:43; unused by any client). -/
def op_id {α : Type} (x : α) : Option α := some x

/-- OCaml: `base_transformer` (walk.ml:45-60): every hook is the identity (`Fun.id`, here `pure`). -/
def base_transformer {m : Type → Type} [Monad m] : Transformer m where
  transform_exp := pure
  transform_prem := pure
  transform_iterexp := pure
  transform_typ := pure
  transform_arg := pure
  transform_path := pure
  transform_var_id := pure
  transform_typ_id := pure
  transform_rel_id := pure
  transform_def_id := pure
  transform_gram_id := pure
  transform_types_of_exp := true

section Transform
variable {m : Type → Type} [Monad m]

mutual

/-- OCaml: `transform_typ` (walk.ml:62-72). Order: children, then the hook on the rebuilt node. -/
def transform_typ (t : Transformer m) : Typ → m Typ
  | ⟨it, at_⟩ => do
    let it' ← transform_typ' t it
    t.transform_typ ⟨it', at_⟩
termination_by typ => sizeOf typ

/-- The `match typ.it with` of `transform_typ` (no OCaml counterpart). -/
def transform_typ' (t : Transformer m) : Typ' → m Typ'
  | .VarT id args => do
    -- OCaml: `VarT (t.transform_typ_id id, List.map (transform_arg t) args)`: args first
    let args' ← args.attach.mapM (fun ⟨a, _⟩ => transform_arg t a)
    let id' ← t.transform_typ_id id
    pure (.VarT id' args')
  | .IterT typ' iter => do
    -- OCaml: `IterT (t_typ typ', transform_iter t iter)`: iter first
    let iter' ← transform_iter t iter
    let typ'' ← transform_typ t typ'
    pure (.IterT typ'' iter')
  | .TupT idtyps => do
    -- per element `(t.transform_var_id id, transform_typ t typ')`: typ' first
    let idtyps' ← idtyps.attach.mapM (fun ⟨idtyp, _⟩ => do
      let typ' ← transform_typ t idtyp.2
      let id' ← t.transform_var_id idtyp.1
      pure (id', typ'))
    pure (.TupT idtyps')
  | t' => pure t'
termination_by it => sizeOf it

/-- OCaml: `transform_exp` (walk.ml:74-111). Order: children, then the note (only if `transform_types_of_exp`),
then the hook on the rebuilt node. -/
def transform_exp (t : Transformer m) : Exp → m Exp
  | ⟨it, at_, note⟩ => do
    let it' ← transform_exp' t it
    let typ' ← if t.transform_types_of_exp then transform_typ t note else pure note
    t.transform_exp ⟨it', at_, typ'⟩
termination_by e => sizeOf e

/-- The `match e.it with` of `transform_exp` (no OCaml counterpart). Binary / ternary constructors: last
operand first (OCaml's right-to-left argument evaluation). -/
def transform_exp' (t : Transformer m) : Exp' → m Exp'
  | .BoolE b => pure (.BoolE b)
  | .NumE n => pure (.NumE n)
  | .TextE s => pure (.TextE s)
  | .VarE id => do
    let id' ← t.transform_var_id id
    pure (.VarE id')
  | .CvtE e1 nt1 nt2 => do
    let e1' ← transform_exp t e1
    pure (.CvtE e1' nt1 nt2)
  | .UnE op nt e1 => do
    let e1' ← transform_exp t e1
    pure (.UnE op nt e1')
  | .BinE op nt e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.BinE op nt e1' e2')
  | .CmpE op nt e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.CmpE op nt e1' e2')
  | .IdxE e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.IdxE e1' e2')
  | .SliceE e1 e2 e3 => do
    let e3' ← transform_exp t e3
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.SliceE e1' e2' e3')
  | .UpdE e1 p e2 => do
    let e2' ← transform_exp t e2
    let p' ← transform_path t p
    let e1' ← transform_exp t e1
    pure (.UpdE e1' p' e2')
  | .ExtE e1 p e2 => do
    let e2' ← transform_exp t e2
    let p' ← transform_path t p
    let e1' ← transform_exp t e1
    pure (.ExtE e1' p' e2')
  | .StrE efs ch => do
    let efs' ← efs.attach.mapM (fun ⟨ef, _⟩ => do
      let e' ← transform_exp t ef.2
      pure (ef.1, e'))
    pure (.StrE efs' ch)
  | .DotE e1 atom => do
    let e1' ← transform_exp t e1
    pure (.DotE e1' atom)
  | .CompE e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.CompE e1' e2')
  | .LenE e1 => do
    let e1' ← transform_exp t e1
    pure (.LenE e1')
  | .TupE es => do
    let es' ← es.attach.mapM (fun ⟨e, _⟩ => transform_exp t e)
    pure (.TupE es')
  | .CallE id as1 => do
    -- OCaml: `CallE (t.transform_def_id id, List.map (transform_arg t) as1)`: the arguments first
    let as1' ← as1.attach.mapM (fun ⟨a, _⟩ => transform_arg t a)
    let id' ← t.transform_def_id id
    pure (.CallE id' as1')
  | .IterE e1 iter => do
    -- OCaml: `IterE (t_exp e1, transform_iterexp t iter)`: the iterexp first
    let iter' ← transform_iterexp t iter
    let e1' ← transform_exp t e1
    pure (.IterE e1' iter')
  | .ProjE e1 i => do
    let e1' ← transform_exp t e1
    pure (.ProjE e1' i)
  | .UncaseE e1 op => do
    let e1' ← transform_exp t e1
    pure (.UncaseE e1' op)
  | .OptE none => pure (.OptE none)
  | .OptE (some e1) => do
    let e1' ← transform_exp t e1
    pure (.OptE (some e1'))
  | .TheE e1 => do
    let e1' ← transform_exp t e1
    pure (.TheE e1')
  | .ListE es => do
    let es' ← es.attach.mapM (fun ⟨e, _⟩ => transform_exp t e)
    pure (.ListE es')
  | .LiftE e1 => do
    let e1' ← transform_exp t e1
    pure (.LiftE e1')
  | .CatE e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.CatE e1' e2')
  | .MemE e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.MemE e1' e2')
  | .CaseE mixop e1 ch => do
    let e1' ← transform_exp t e1
    pure (.CaseE mixop e1' ch)
  | .SubE e1 t1 t2 => do
    -- OCaml bug-compatible: the two types `t1`, `t2` are NOT transformed (walk.ml:107)
    let e1' ← transform_exp t e1
    pure (.SubE e1' t1 t2)
  | .IfE e1 e2 e3 => do
    let e3' ← transform_exp t e3
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.IfE e1' e2' e3')
termination_by it => sizeOf it

/-- OCaml: `transform_iter` (walk.ml:113-117). No node hook. -/
def transform_iter (t : Transformer m) : Iter → m Iter
  | .ListN exp (some id) => do
    -- OCaml: `ListN (transform_exp t exp, Some (t.transform_var_id id))`: the id FIRST
    let id' ← t.transform_var_id id
    let exp' ← transform_exp t exp
    pure (.ListN exp' (some id'))
  | .ListN exp none => do
    let exp' ← transform_exp t exp
    pure (.ListN exp' none)
  | iter => pure iter
termination_by iter => sizeOf iter

/-- OCaml: `transform_iterexp` (walk.ml:119-122). Order: the binder list (per pair: exp, then id), the iter, the hook. -/
def transform_iterexp (t : Transformer m) : Iterexp → m Iterexp
  | (iter, ides) => do
    let ides' ← ides.attach.mapM (fun ⟨ide, _⟩ => do
      let e' ← transform_exp t ide.2
      let id' ← t.transform_var_id ide.1
      pure (id', e'))
    let iter' ← transform_iter t iter
    t.transform_iterexp (iter', ides')
termination_by ie => sizeOf ie

/-- OCaml: `transform_path` (walk.ml:124-133). The note is ALWAYS transformed (independently of
`transform_types_of_exp`). -/
def transform_path (t : Transformer m) : Path → m Path
  | ⟨it, at_, note⟩ => do
    let it' ← transform_path' t it
    let note' ← transform_typ t note
    t.transform_path ⟨it', at_, note'⟩
termination_by p => sizeOf p

/-- The `match p.it with` of `transform_path` (no OCaml counterpart). -/
def transform_path' (t : Transformer m) : Path' → m Path'
  | .RootP => pure .RootP
  | .DotP p' a => do
    let p'' ← transform_path t p'
    pure (.DotP p'' a)
  | .IdxP p' e => do
    let e' ← transform_exp t e
    let p'' ← transform_path t p'
    pure (.IdxP p'' e')
  | .SliceP p' e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    let p'' ← transform_path t p'
    pure (.SliceP p'' e1' e2')
termination_by it => sizeOf it

/-- OCaml: `transform_arg` (walk.ml:135-144). -/
def transform_arg (t : Transformer m) : Arg → m Arg
  | ⟨it, at_⟩ => do
    let it' ← transform_arg' t it
    t.transform_arg ⟨it', at_⟩
termination_by a => sizeOf a

/-- The `match a.it with` of `transform_arg` (no OCaml counterpart). -/
def transform_arg' (t : Transformer m) : Arg' → m Arg'
  | .ExpA e => do
    let e' ← transform_exp t e
    pure (.ExpA e')
  | .TypA typ => do
    let typ' ← transform_typ t typ
    pure (.TypA typ')
  | .DefA id => do
    let id' ← t.transform_def_id id
    pure (.DefA id')
  | .GramA sym => do
    let sym' ← transform_sym t sym
    pure (.GramA sym')
termination_by it => sizeOf it

/-- OCaml: `transform_sym` (walk.ml:166-177). No node hook. -/
def transform_sym (t : Transformer m) : Sym → m Sym
  | ⟨.VarG id args, at_⟩ => do
    let args' ← args.attach.mapM (fun ⟨a, _⟩ => transform_arg t a)
    let id' ← t.transform_gram_id id
    pure ⟨.VarG id' args', at_⟩
  | ⟨.NumG i, at_⟩ => pure ⟨.NumG i, at_⟩
  | ⟨.TextG st, at_⟩ => pure ⟨.TextG st, at_⟩
  | ⟨.EpsG, at_⟩ => pure ⟨.EpsG, at_⟩
  | ⟨.SeqG syms, at_⟩ => do
    let syms' ← syms.attach.mapM (fun ⟨s, _⟩ => transform_sym t s)
    pure ⟨.SeqG syms', at_⟩
  | ⟨.AltG syms, at_⟩ => do
    let syms' ← syms.attach.mapM (fun ⟨s, _⟩ => transform_sym t s)
    pure ⟨.AltG syms', at_⟩
  | ⟨.RangeG s1 s2, at_⟩ => do
    let s2' ← transform_sym t s2
    let s1' ← transform_sym t s1
    pure ⟨.RangeG s1' s2', at_⟩
  | ⟨.IterG s1 iterexp, at_⟩ => do
    let iterexp' ← transform_iterexp t iterexp
    let s1' ← transform_sym t s1
    pure ⟨.IterG s1' iterexp', at_⟩
  | ⟨.AttrG e s1, at_⟩ => do
    let s1' ← transform_sym t s1
    let e' ← transform_exp t e
    pure ⟨.AttrG e' s1', at_⟩
termination_by s => sizeOf s

end

/-- OCaml: `transform_param` (walk.ml:158-164). No node hook. -/
def transform_param (t : Transformer m) : Param → m Param
  | ⟨.ExpP id typ, at_⟩ => do
    let typ' ← transform_typ t typ
    let id' ← t.transform_var_id id
    pure ⟨.ExpP id' typ', at_⟩
  | ⟨.TypP id, at_⟩ => do
    let id' ← t.transform_typ_id id
    pure ⟨.TypP id', at_⟩
  | ⟨.DefP id params typ, at_⟩ => do
    let typ' ← transform_typ t typ
    let params' ← params.attach.mapM (fun ⟨p, _⟩ => transform_param t p)
    let id' ← t.transform_def_id id
    pure ⟨.DefP id' params' typ', at_⟩
  | ⟨.GramP id params typ, at_⟩ => do
    let typ' ← transform_typ t typ
    let params' ← params.attach.mapM (fun ⟨p, _⟩ => transform_param t p)
    let id' ← t.transform_gram_id id
    pure ⟨.GramP id' params' typ', at_⟩
termination_by p => sizeOf p

mutual

/-- OCaml: `transform_prem` (walk.ml:146-156). -/
def transform_prem (t : Transformer m) : Prem → m Prem
  | ⟨it, at_⟩ => do
    let it' ← transform_prem' t it
    t.transform_prem ⟨it', at_⟩
termination_by p => sizeOf p

/-- The `match p.it with` of `transform_prem` (no OCaml counterpart). -/
def transform_prem' (t : Transformer m) : Prem' → m Prem'
  | .RulePr id args op e => do
    let e' ← transform_exp t e
    let args' ← args.attach.mapM (fun ⟨a, _⟩ => transform_arg t a)
    let id' ← t.transform_rel_id id
    pure (.RulePr id' args' op e')
  | .IfPr e => do
    let e' ← transform_exp t e
    pure (.IfPr e')
  | .LetPr quants e1 e2 => do
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    let quants' ← quants.attach.mapM (fun ⟨q, _⟩ => transform_param t q)
    pure (.LetPr quants' e1' e2')
  | .ElsePr => pure .ElsePr
  | .IterPr p ie => do
    let ie' ← transform_iterexp t ie
    let p' ← transform_prem t p
    pure (.IterPr p' ie')
  | .NegPr p => do
    let p' ← transform_prem t p
    pure (.NegPr p')
termination_by it => sizeOf it

end

/-- OCaml: `transform_deftyp` (walk.ml:179-188). Hints, atoms and mixops are not visited. Per field / case:
premises, quants, type. -/
def transform_deftyp (t : Transformer m) : Deftyp → m Deftyp
  | ⟨.AliasT typ, at_⟩ => do
    let typ' ← transform_typ t typ
    pure ⟨.AliasT typ', at_⟩
  | ⟨.StructT typfields, at_⟩ => do
    let typfields' ← typfields.mapM (fun (a, (typ, quants, prems), hints) => do
      let prems' ← prems.mapM (fun p => transform_prem t p)
      let quants' ← quants.mapM (fun q => transform_param t q)
      let typ' ← transform_typ t typ
      pure (a, (typ', quants', prems'), hints))
    pure ⟨.StructT typfields', at_⟩
  | ⟨.VariantT typcases, at_⟩ => do
    let typcases' ← typcases.mapM (fun (mx, (typ, quants, prems), hints) => do
      let prems' ← prems.mapM (fun p => transform_prem t p)
      let quants' ← quants.mapM (fun q => transform_param t q)
      let typ' ← transform_typ t typ
      pure (mx, (typ', quants', prems'), hints))
    pure ⟨.VariantT typcases', at_⟩

/-- OCaml: `transform_clause` (walk.ml:190-193). Order: prems, exp, args, quants. -/
def transform_clause (t : Transformer m) : Clause → m Clause
  | ⟨.DefD quants args exp prems, at_⟩ => do
    let prems' ← prems.mapM (fun p => transform_prem t p)
    let exp' ← transform_exp t exp
    let args' ← args.mapM (fun a => transform_arg t a)
    let quants' ← quants.mapM (fun q => transform_param t q)
    pure ⟨.DefD quants' args' exp' prems', at_⟩

/-- OCaml: `transform_rule` (walk.ml:195-197). Order: prems, exp, quants, then `transform_rel_id` on the RULE's
own name (the ids of rules are rule names, but the OCaml applies the relation-id hook: kept). -/
def transform_rule (t : Transformer m) : Rule → m Rule
  | ⟨.RuleD id quants mixop exp prems, at_⟩ => do
    let prems' ← prems.mapM (fun p => transform_prem t p)
    let exp' ← transform_exp t exp
    let quants' ← quants.mapM (fun q => transform_param t q)
    let id' ← t.transform_rel_id id
    pure ⟨.RuleD id' quants' mixop exp' prems', at_⟩

/-- OCaml: `transform_inst` (walk.ml:199-202). Order: deftyp, args, quants. -/
def transform_inst (t : Transformer m) : Inst → m Inst
  | ⟨.InstD quants args deftyp, at_⟩ => do
    let deftyp' ← transform_deftyp t deftyp
    let args' ← args.mapM (fun a => transform_arg t a)
    let quants' ← quants.mapM (fun q => transform_param t q)
    pure ⟨.InstD quants' args' deftyp', at_⟩

/-- OCaml: `transform_prod` (walk.ml:204-207). Order: prems, exp, sym, quants. -/
def transform_prod (t : Transformer m) : Prod → m Prod
  | ⟨.ProdD quants sym exp prems, at_⟩ => do
    let prems' ← prems.mapM (fun p => transform_prem t p)
    let exp' ← transform_exp t exp
    let sym' ← transform_sym t sym
    let quants' ← quants.mapM (fun q => transform_param t q)
    pure ⟨.ProdD quants' sym' exp' prems', at_⟩

/-- OCaml: `transform_def` (walk.ml:209-216). `HintD` is unchanged (hint ids and expressions are never visited). -/
def transform_def (t : Transformer m) : Def → m Def
  | ⟨.TypD id params insts, at_⟩ => do
    let insts' ← insts.mapM (fun i => transform_inst t i)
    let params' ← params.mapM (fun p => transform_param t p)
    let id' ← t.transform_typ_id id
    pure ⟨.TypD id' params' insts', at_⟩
  | ⟨.RelD id params mx typ rules, at_⟩ => do
    let rules' ← rules.mapM (fun r => transform_rule t r)
    let typ' ← transform_typ t typ
    let params' ← params.mapM (fun p => transform_param t p)
    let id' ← t.transform_rel_id id
    pure ⟨.RelD id' params' mx typ' rules', at_⟩
  | ⟨.DecD id params typ clauses, at_⟩ => do
    let clauses' ← clauses.mapM (fun c => transform_clause t c)
    let typ' ← transform_typ t typ
    let params' ← params.mapM (fun p => transform_param t p)
    let id' ← t.transform_def_id id
    pure ⟨.DecD id' params' typ' clauses', at_⟩
  | ⟨.GramD id params typ prods, at_⟩ => do
    let prods' ← prods.mapM (fun p => transform_prod t p)
    let typ' ← transform_typ t typ
    let params' ← params.mapM (fun p => transform_param t p)
    let id' ← t.transform_gram_id id
    pure ⟨.GramD id' params' typ' prods', at_⟩
  | ⟨.RecD defs, at_⟩ => do
    let defs' ← defs.attach.mapM (fun ⟨d, _⟩ => transform_def t d)
    pure ⟨.RecD defs', at_⟩
  | d' => pure d'
termination_by d => sizeOf d

end Transform

/-! ## Collection traversal -/

/-- OCaml: `type 'a collector` (walk.ml:220-230), with monadic hooks (`default` and `compose` stay pure). -/
structure Collector (m : Type → Type) (α : Type) where
  default : α
  compose : α → α → α
  collect_exp : Exp → m (α × Bool)
  collect_path : Path → m (α × Bool)
  collect_quant : Quant → m (α × Bool)
  collect_prem : Prem → m (α × Bool)
  collect_iterexp : Iterexp → m (α × Bool)
  collect_typ : Typ → m (α × Bool)
  collect_arg : Arg → m (α × Bool)

/-- OCaml: `no_collect default = fun _ -> (default, true)` (walk.ml:232). -/
def no_collect {m : Type → Type} [Monad m] {α β : Type} (default : α) : β → m (α × Bool) :=
  fun _ => pure (default, true)

/-- OCaml: `base_collector default compose` (walk.ml:234-244). -/
def base_collector {m : Type → Type} [Monad m] {α : Type} (default : α) (compose : α → α → α) : Collector m α where
  default := default
  compose := compose
  collect_exp := no_collect default
  collect_path := no_collect default
  collect_quant := no_collect default
  collect_prem := no_collect default
  collect_iterexp := no_collect default
  collect_typ := no_collect default
  collect_arg := no_collect default

section Collect
variable {m : Type → Type} [Monad m] {α : Type}

/-- OCaml: `compose_list c f traverse_list = List.fold_right (fun v acc -> c.compose (f v) acc) traverse_list c.default`
(walk.ml:246-247). `f` is applied to the LAST element first (OCaml's `fold_right` computes `acc` before `f v`).
In the traversals below it is called on `xs.attach` (with a function on the subtype), so that the recursive calls
see `x ∈ xs` for the termination proof; this does not change the order of anything. -/
def compose_list {β : Type} (c : Collector m α) (f : β → m α) (xs : List β) : m α :=
  xs.foldrM (fun v acc => do
    let r ← f v
    pure (c.compose r acc)) c.default

mutual

/-- OCaml: `collect_typ` (walk.ml:249-261). Children first (eagerly), then the hook; result `res $@ children`
or `res $@ default` when the hook answers `continue = false`. -/
def collect_typ (c : Collector m α) : Typ → m α
  | ⟨it, at_⟩ => do
    let traverse_list ← collect_typ' c it
    let (res, continue_) ← c.collect_typ ⟨it, at_⟩
    pure (c.compose res (if continue_ then traverse_list else c.default))
termination_by typ => sizeOf typ

/-- The `match typ.it with` of `collect_typ` (no OCaml counterpart). -/
def collect_typ' (c : Collector m α) : Typ' → m α
  | .VarT _ args => compose_list c (fun ⟨a, _⟩ => collect_arg c a) args.attach
  | .IterT typ' iter => do
    -- `c_typ typ' $@ collect_iter c iter`: the second operand first
    let r2 ← collect_iter c iter
    let r1 ← collect_typ c typ'
    pure (c.compose r1 r2)
  | .TupT idtyps => compose_list c (fun ⟨idtyp, _⟩ => collect_typ c idtyp.2) idtyps.attach
  | _ => pure c.default
termination_by it => sizeOf it

/-- OCaml: `collect_exp` (walk.ml:263-286). Notes are never traversed. -/
def collect_exp (c : Collector m α) : Exp → m α
  | ⟨it, at_, note⟩ => do
    let traverse_list ← collect_exp' c it
    let (res, continue_) ← c.collect_exp ⟨it, at_, note⟩
    pure (c.compose res (if continue_ then traverse_list else c.default))
termination_by e => sizeOf e

/-- The `match e.it with` of `collect_exp` (no OCaml counterpart). `a $@ b $@ c` is `compose (compose a b) c`,
evaluated from the last operand to the first. -/
def collect_exp' (c : Collector m α) : Exp' → m α
  | .VarE _ | .BoolE _ | .NumE _ | .OptE none | .TextE _ => pure c.default
  | .CvtE e1 _ _ | .DotE e1 _ | .LenE e1 | .ProjE e1 _ | .UncaseE e1 _ | .OptE (some e1)
  | .TheE e1 | .LiftE e1 | .CaseE _ e1 _ | .UnE _ _ e1 => collect_exp c e1
  | .BinE _ _ e1 e2 | .CmpE _ _ e1 e2 | .CompE e1 e2 | .CatE e1 e2 | .MemE e1 e2 | .IdxE e1 e2 => do
    let r2 ← collect_exp c e2
    let r1 ← collect_exp c e1
    pure (c.compose r1 r2)
  | .IfE e1 e2 e3 | .SliceE e1 e2 e3 => do
    let r3 ← collect_exp c e3
    let r2 ← collect_exp c e2
    let r1 ← collect_exp c e1
    pure (c.compose (c.compose r1 r2) r3)
  | .UpdE e1 p e2 | .ExtE e1 p e2 => do
    let r2 ← collect_exp c e2
    let rp ← collect_path c p
    let r1 ← collect_exp c e1
    pure (c.compose (c.compose r1 rp) r2)
  | .StrE efs _ => compose_list c (fun ⟨ef, _⟩ => collect_exp c ef.2) efs.attach
  | .ListE es | .TupE es => compose_list c (fun ⟨e, _⟩ => collect_exp c e) es.attach
  | .CallE _ as1 => compose_list c (fun ⟨a, _⟩ => collect_arg c a) as1.attach
  | .IterE e1 iter => do
    let r2 ← collect_iterexp c iter
    let r1 ← collect_exp c e1
    pure (c.compose r1 r2)
  | .SubE e1 t1 t2 => do
    -- unlike `transform_exp`, the two types ARE collected
    let r3 ← collect_typ c t2
    let r2 ← collect_typ c t1
    let r1 ← collect_exp c e1
    pure (c.compose (c.compose r1 r2) r3)
termination_by it => sizeOf it

/-- OCaml: `collect_iter` (walk.ml:288-291). No hook. -/
def collect_iter (c : Collector m α) : Iter → m α
  | .ListN exp _ => collect_exp c exp
  | _ => pure c.default
termination_by iter => sizeOf iter

/-- OCaml: `collect_iterexp` (walk.ml:293-299). -/
def collect_iterexp (c : Collector m α) : Iterexp → m α
  | (iter, ides) => do
    let r2 ← compose_list c (fun ⟨ide, _⟩ => collect_exp c ide.2) ides.attach
    let r1 ← collect_iter c iter
    let (res, continue_) ← c.collect_iterexp (iter, ides)
    pure (c.compose res (if continue_ then c.compose r1 r2 else c.default))
termination_by ie => sizeOf ie

/-- OCaml: `collect_path` (walk.ml:301-312). -/
def collect_path (c : Collector m α) : Path → m α
  | ⟨it, at_, note⟩ => do
    let traverse_list ← collect_path' c it
    let (res, continue_) ← c.collect_path ⟨it, at_, note⟩
    pure (c.compose res (if continue_ then traverse_list else c.default))
termination_by p => sizeOf p

/-- The `match p.it with` of `collect_path` (no OCaml counterpart). -/
def collect_path' (c : Collector m α) : Path' → m α
  | .RootP => pure c.default
  | .DotP p' _ => collect_path c p'
  | .IdxP p' e => do
    let r2 ← collect_exp c e
    let r1 ← collect_path c p'
    pure (c.compose r1 r2)
  | .SliceP p' e1 e2 => do
    let r3 ← collect_exp c e2
    let r2 ← collect_exp c e1
    let r1 ← collect_path c p'
    pure (c.compose (c.compose r1 r2) r3)
termination_by it => sizeOf it

/-- OCaml: `collect_arg` (walk.ml:314-325). `DefA` collects `default`. -/
def collect_arg (c : Collector m α) : Arg → m α
  | ⟨it, at_⟩ => do
    let traverse_list ← collect_arg' c it
    let (res, continue_) ← c.collect_arg ⟨it, at_⟩
    pure (c.compose res (if continue_ then traverse_list else c.default))
termination_by a => sizeOf a

/-- The `match a.it with` of `collect_arg` (no OCaml counterpart). -/
def collect_arg' (c : Collector m α) : Arg' → m α
  | .ExpA e => collect_exp c e
  | .TypA typ => collect_typ c typ
  | .GramA s => collect_sym c s
  | _ => pure c.default
termination_by it => sizeOf it

/-- OCaml: `collect_sym` (walk.ml:356-367). No hook. -/
def collect_sym (c : Collector m α) : Sym → m α
  | ⟨.VarG _ args, _⟩ => compose_list c (fun ⟨a, _⟩ => collect_arg c a) args.attach
  | ⟨.NumG _, _⟩ | ⟨.TextG _, _⟩ | ⟨.EpsG, _⟩ => pure c.default
  | ⟨.SeqG syms, _⟩ | ⟨.AltG syms, _⟩ => compose_list c (fun ⟨s, _⟩ => collect_sym c s) syms.attach
  | ⟨.RangeG s1 s2, _⟩ => do
    let r2 ← collect_sym c s2
    let r1 ← collect_sym c s1
    pure (c.compose r1 r2)
  | ⟨.IterG s1 iterexp, _⟩ => do
    let r2 ← collect_iterexp c iterexp
    let r1 ← collect_sym c s1
    pure (c.compose r1 r2)
  | ⟨.AttrG e s1, _⟩ => do
    let r2 ← collect_sym c s1
    let r1 ← collect_exp c e
    pure (c.compose r1 r2)
termination_by s => sizeOf s

end

/-- OCaml: `collect_param` (walk.ml:341-347). No hook (the `collect_quant` hook is NOT consulted here). -/
def collect_param (c : Collector m α) : Param → m α
  | ⟨.ExpP _ typ, _⟩ => collect_typ c typ
  | ⟨.TypP _, _⟩ => pure c.default
  | ⟨.DefP _ params typ, _⟩ | ⟨.GramP _ params typ, _⟩ => do
    let r2 ← collect_typ c typ
    let r1 ← compose_list c (fun ⟨p, _⟩ => collect_param c p) params.attach
    pure (c.compose r1 r2)
termination_by p => sizeOf p

mutual

/-- OCaml: `collect_prem` (walk.ml:327-339). Quants of `LetPr` go through `collect_param`. -/
def collect_prem (c : Collector m α) : Prem → m α
  | ⟨it, at_⟩ => do
    let traverse_list ← collect_prem' c it
    let (res, continue_) ← c.collect_prem ⟨it, at_⟩
    pure (c.compose res (if continue_ then traverse_list else c.default))
termination_by p => sizeOf p

/-- The `match p.it with` of `collect_prem` (no OCaml counterpart). -/
def collect_prem' (c : Collector m α) : Prem' → m α
  | .RulePr _ args _ e => do
    let r2 ← collect_exp c e
    let r1 ← compose_list c (fun ⟨a, _⟩ => collect_arg c a) args.attach
    pure (c.compose r1 r2)
  | .IfPr e => collect_exp c e
  | .LetPr quants e1 e2 => do
    let r3 ← collect_exp c e2
    let r2 ← collect_exp c e1
    let r1 ← compose_list c (fun ⟨q, _⟩ => collect_param c q) quants.attach
    pure (c.compose (c.compose r1 r2) r3)
  | .ElsePr => pure c.default
  | .IterPr p ie => do
    let r2 ← collect_iterexp c ie
    let r1 ← collect_prem c p
    pure (c.compose r1 r2)
  | .NegPr p => collect_prem c p
termination_by it => sizeOf it

end

/-- OCaml: `collect_quant` (walk.ml:349-354). NEVER called by any other `collect_*`: only a client calling it
directly fires the `collect_quant` hook. -/
def collect_quant (c : Collector m α) (q : Quant) : m α := do
  let traverse_list ← collect_param c q
  let (res, continue_) ← c.collect_quant q
  pure (c.compose res (if continue_ then traverse_list else c.default))

/-- OCaml: `collect_deftyp` (walk.ml:369-374). Per field / case: `(typ $@ quants) $@ prems`, evaluated prems first.
Hints are ignored. -/
def collect_deftyp (c : Collector m α) : Deftyp → m α
  | ⟨.AliasT typ, _⟩ => collect_typ c typ
  | ⟨.StructT typfields, _⟩ =>
    compose_list c (fun (_, (typ, quants, prems), _) => do
      let r3 ← compose_list c (collect_prem c) prems
      let r2 ← compose_list c (collect_param c) quants
      let r1 ← collect_typ c typ
      pure (c.compose (c.compose r1 r2) r3)) typfields
  | ⟨.VariantT typcases, _⟩ =>
    compose_list c (fun (_, (typ, quants, prems), _) => do
      let r3 ← compose_list c (collect_prem c) prems
      let r2 ← compose_list c (collect_param c) quants
      let r1 ← collect_typ c typ
      pure (c.compose (c.compose r1 r2) r3)) typcases

/-- OCaml: `collect_clause` (walk.ml:376-379). -/
def collect_clause (c : Collector m α) : Clause → m α
  | ⟨.DefD quants args exp prems, _⟩ => do
    let r4 ← compose_list c (collect_prem c) prems
    let r3 ← collect_exp c exp
    let r2 ← compose_list c (collect_arg c) args
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose (c.compose r1 r2) r3) r4)

/-- OCaml: `collect_rule` (walk.ml:381-384). -/
def collect_rule (c : Collector m α) : Rule → m α
  | ⟨.RuleD _ quants _ exp prems, _⟩ => do
    let r3 ← compose_list c (collect_prem c) prems
    let r2 ← collect_exp c exp
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose r1 r2) r3)

/-- OCaml: `collect_inst` (walk.ml:386-389). -/
def collect_inst (c : Collector m α) : Inst → m α
  | ⟨.InstD quants args deftyp, _⟩ => do
    let r3 ← collect_deftyp c deftyp
    let r2 ← compose_list c (collect_arg c) args
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose r1 r2) r3)

/-- OCaml: `collect_prod` (walk.ml:391-394). -/
def collect_prod (c : Collector m α) : Prod → m α
  | ⟨.ProdD quants sym exp prems, _⟩ => do
    let r4 ← compose_list c (collect_prem c) prems
    let r3 ← collect_exp c exp
    let r2 ← collect_sym c sym
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose (c.compose r1 r2) r3) r4)

/-- OCaml: `collect_def` (walk.ml:396-404). `HintD` collects `default`. -/
def collect_def (c : Collector m α) : Def → m α
  | ⟨.TypD _ params insts, _⟩ => do
    let r2 ← compose_list c (collect_inst c) insts
    let r1 ← compose_list c (collect_param c) params
    pure (c.compose r1 r2)
  | ⟨.RelD _ params _ typ rules, _⟩ => do
    let r3 ← compose_list c (collect_rule c) rules
    let r2 ← collect_typ c typ
    let r1 ← compose_list c (collect_param c) params
    pure (c.compose (c.compose r1 r2) r3)
  | ⟨.DecD _ params typ clauses, _⟩ => do
    let r3 ← compose_list c (collect_clause c) clauses
    let r2 ← collect_typ c typ
    let r1 ← compose_list c (collect_param c) params
    pure (c.compose (c.compose r1 r2) r3)
  | ⟨.GramD _ params typ prods, _⟩ => do
    let r3 ← compose_list c (collect_prod c) prods
    let r2 ← collect_typ c typ
    let r1 ← compose_list c (collect_param c) params
    pure (c.compose (c.compose r1 r2) r3)
  | ⟨.RecD defs, _⟩ => compose_list c (fun ⟨d, _⟩ => collect_def c d) defs.attach
  | _ => pure c.default
termination_by d => sizeOf d

end Collect

/-! ## Concrete base collectors (walk.ml:406-410) -/

/-- OCaml: `exists_base_checker = base_collector false (||)`. (`(||)` as a first-class function does not
short-circuit: both operands are already evaluated.) -/
def exists_base_checker {m : Type → Type} [Monad m] : Collector m Bool := base_collector false (· || ·)

/-- OCaml: `forall_base_checker = base_collector true (&&)`. -/
def forall_base_checker {m : Type → Type} [Monad m] : Collector m Bool := base_collector true (· && ·)

/-! ## Sanity lemmas (no OCaml counterpart)

* `transform_def_base` & co.: the base transformer is the identity, in every lawful monad (so in `Id`), for the
  flag `transform_types_of_exp = true` (the base value); every `transform_*` has its `_base` lemma.
* `collect_def_base` & co.: a collector whose hooks are all `no_collect default` returns `default`, provided
  `compose default default = default`; instances `collect_def_exists_base` / `collect_def_forall_base`.
-/

set_option linter.unusedSectionVars false
section Sanity
variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem mapM_pure_of_mem {α : Type} {xs : List α} {f : α → m α} (h : ∀ x ∈ xs, f x = pure x) :
    xs.mapM f = pure xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (by simp), pure_bind]
    rw [ih (fun y hy => h y (by simp [hy]))]
    simp

theorem attach_mapM_pure {α : Type} {xs : List α} {f : {x // x ∈ xs} → m α}
    (h : ∀ x (hx : x ∈ xs), f ⟨x, hx⟩ = pure x) : xs.attach.mapM f = pure xs := by
  have key : ∀ ys : List {x // x ∈ xs}, (∀ y ∈ ys, f y = pure y.1) → ys.mapM f = pure ys.unattach := by
    intro ys
    induction ys with
    | nil => intro _; simp
    | cons y ys ih =>
      intro hy
      simp only [List.mapM_cons, hy y (by simp), pure_bind]
      rw [ih (fun z hz => hy z (by simp [hz]))]
      simp
  have := key xs.attach (fun y _ => h y.1 y.2)
  simpa using this

@[simp] theorem base_transformer_exp : (base_transformer (m := m)).transform_exp = pure := rfl
@[simp] theorem base_transformer_prem : (base_transformer (m := m)).transform_prem = pure := rfl
@[simp] theorem base_transformer_iterexp : (base_transformer (m := m)).transform_iterexp = pure := rfl
@[simp] theorem base_transformer_typ : (base_transformer (m := m)).transform_typ = pure := rfl
@[simp] theorem base_transformer_arg : (base_transformer (m := m)).transform_arg = pure := rfl
@[simp] theorem base_transformer_path : (base_transformer (m := m)).transform_path = pure := rfl
@[simp] theorem base_transformer_var_id : (base_transformer (m := m)).transform_var_id = pure := rfl
@[simp] theorem base_transformer_typ_id : (base_transformer (m := m)).transform_typ_id = pure := rfl
@[simp] theorem base_transformer_rel_id : (base_transformer (m := m)).transform_rel_id = pure := rfl
@[simp] theorem base_transformer_def_id : (base_transformer (m := m)).transform_def_id = pure := rfl
@[simp] theorem base_transformer_gram_id : (base_transformer (m := m)).transform_gram_id = pure := rfl
@[simp] theorem base_transformer_types : (base_transformer (m := m)).transform_types_of_exp = true := rfl


mutual
theorem transform_typ_base : ∀ typ : Typ, transform_typ (base_transformer (m := m)) typ = pure typ
  | ⟨it, at_⟩ => by
    have h := transform_typ'_base it
    simp [transform_typ, h]
termination_by typ => sizeOf typ
theorem transform_typ'_base : ∀ it : Typ', transform_typ' (base_transformer (m := m)) it = pure it
  | .VarT id args => by
    have IH : ∀ a ∈ args, transform_arg (base_transformer (m := m)) a = pure a := fun a ha => transform_arg_base a
    simp [transform_typ']
    rw [mapM_pure_of_mem IH]
    simp
  | .IterT typ iter => by
    have h1 := transform_iter_base iter
    have h2 := transform_typ_base typ
    simp [transform_typ', h1, h2]
  | .TupT idtyps => by
    have IH : ∀ x ∈ idtyps, transform_typ (base_transformer (m := m)) x.2 = pure x.2 := fun x hx => transform_typ_base x.2
    simp [transform_typ']
    rw [attach_mapM_pure]
    · simp
    · intro x hx
      simp [IH x hx]
  | .BoolT => by simp [transform_typ']
  | .NumT _ => by simp [transform_typ']
  | .TextT => by simp [transform_typ']
termination_by it => sizeOf it
theorem transform_exp_base : ∀ e : Exp, transform_exp (base_transformer (m := m)) e = pure e
  | ⟨it, at_, note⟩ => by
    have h := transform_exp'_base it
    have h2 := transform_typ_base note
    simp [transform_exp, h, h2]
termination_by e => sizeOf e
theorem transform_exp'_base : ∀ it : Exp', transform_exp' (base_transformer (m := m)) it = pure it
  | .BoolE _ => by simp [transform_exp']
  | .NumE _ => by simp [transform_exp']
  | .TextE _ => by simp [transform_exp']
  | .VarE _ => by simp [transform_exp']
  | .CvtE e1 _ _ => by simp [transform_exp', transform_exp_base e1]
  | .UnE _ _ e1 => by simp [transform_exp', transform_exp_base e1]
  | .BinE _ _ e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .CmpE _ _ e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .IdxE e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .SliceE e1 e2 e3 => by
    simp [transform_exp', transform_exp_base e1, transform_exp_base e2, transform_exp_base e3]
  | .UpdE e1 p e2 => by
    simp [transform_exp', transform_exp_base e1, transform_path_base p, transform_exp_base e2]
  | .ExtE e1 p e2 => by
    simp [transform_exp', transform_exp_base e1, transform_path_base p, transform_exp_base e2]
  | .StrE efs _ => by
    have IH : ∀ x ∈ efs, transform_exp (base_transformer (m := m)) x.2 = pure x.2 := fun x hx => transform_exp_base x.2
    simp [transform_exp']
    rw [attach_mapM_pure]
    · simp
    · intro x hx
      simp [IH x hx]
  | .DotE e1 _ => by simp [transform_exp', transform_exp_base e1]
  | .CompE e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .LenE e1 => by simp [transform_exp', transform_exp_base e1]
  | .TupE es => by
    have IH : ∀ x ∈ es, transform_exp (base_transformer (m := m)) x = pure x := fun x hx => transform_exp_base x
    simp [transform_exp']
    rw [mapM_pure_of_mem IH]
    simp
  | .CallE id as1 => by
    have IH : ∀ a ∈ as1, transform_arg (base_transformer (m := m)) a = pure a := fun a ha => transform_arg_base a
    simp [transform_exp']
    rw [mapM_pure_of_mem IH]
    simp
  | .IterE e1 iter => by simp [transform_exp', transform_exp_base e1, transform_iterexp_base iter]
  | .ProjE e1 _ => by simp [transform_exp', transform_exp_base e1]
  | .UncaseE e1 _ => by simp [transform_exp', transform_exp_base e1]
  | .OptE none => by simp [transform_exp']
  | .OptE (some e1) => by simp [transform_exp', transform_exp_base e1]
  | .TheE e1 => by simp [transform_exp', transform_exp_base e1]
  | .ListE es => by
    have IH : ∀ x ∈ es, transform_exp (base_transformer (m := m)) x = pure x := fun x hx => transform_exp_base x
    simp [transform_exp']
    rw [mapM_pure_of_mem IH]
    simp
  | .LiftE e1 => by simp [transform_exp', transform_exp_base e1]
  | .CatE e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .MemE e1 e2 => by simp [transform_exp', transform_exp_base e1, transform_exp_base e2]
  | .CaseE _ e1 _ => by simp [transform_exp', transform_exp_base e1]
  | .SubE e1 _ _ => by simp [transform_exp', transform_exp_base e1]
  | .IfE e1 e2 e3 => by
    simp [transform_exp', transform_exp_base e1, transform_exp_base e2, transform_exp_base e3]
termination_by it => sizeOf it
theorem transform_iter_base : ∀ iter : Iter, transform_iter (base_transformer (m := m)) iter = pure iter
  | .Opt => by simp [transform_iter]
  | .List => by simp [transform_iter]
  | .List1 => by simp [transform_iter]
  | .ListN e (some _) => by simp [transform_iter, transform_exp_base e]
  | .ListN e none => by simp [transform_iter, transform_exp_base e]
termination_by iter => sizeOf iter
theorem transform_iterexp_base : ∀ ie : Iterexp, transform_iterexp (base_transformer (m := m)) ie = pure ie
  | (iter, ides) => by
    have IH : ∀ x ∈ ides, transform_exp (base_transformer (m := m)) x.2 = pure x.2 := fun x hx => transform_exp_base x.2
    simp [transform_iterexp, transform_iter_base iter]
    rw [attach_mapM_pure]
    · simp
    · intro x hx
      simp [IH x hx]
termination_by ie => sizeOf ie
theorem transform_path_base : ∀ p : Path, transform_path (base_transformer (m := m)) p = pure p
  | ⟨it, at_, note⟩ => by
    have h := transform_path'_base it
    have h2 := transform_typ_base note
    simp [transform_path, h, h2]
termination_by p => sizeOf p
theorem transform_path'_base : ∀ it : Path', transform_path' (base_transformer (m := m)) it = pure it
  | .RootP => by simp [transform_path']
  | .DotP p _ => by simp [transform_path', transform_path_base p]
  | .IdxP p e => by simp [transform_path', transform_path_base p, transform_exp_base e]
  | .SliceP p e1 e2 => by
    simp [transform_path', transform_path_base p, transform_exp_base e1, transform_exp_base e2]
termination_by it => sizeOf it
theorem transform_arg_base : ∀ a : Arg, transform_arg (base_transformer (m := m)) a = pure a
  | ⟨it, at_⟩ => by
    have h := transform_arg'_base it
    simp [transform_arg, h]
termination_by a => sizeOf a
theorem transform_arg'_base : ∀ it : Arg', transform_arg' (base_transformer (m := m)) it = pure it
  | .ExpA e => by simp [transform_arg', transform_exp_base e]
  | .TypA t => by simp [transform_arg', transform_typ_base t]
  | .DefA _ => by simp [transform_arg']
  | .GramA g => by simp [transform_arg', transform_sym_base g]
termination_by it => sizeOf it
theorem transform_sym_base : ∀ s : Sym, transform_sym (base_transformer (m := m)) s = pure s
  | ⟨.VarG id args, at_⟩ => by
    have IH : ∀ a ∈ args, transform_arg (base_transformer (m := m)) a = pure a := fun a ha => transform_arg_base a
    simp [transform_sym]
    rw [mapM_pure_of_mem IH]
    simp
  | ⟨.NumG _, _⟩ => by simp [transform_sym]
  | ⟨.TextG _, _⟩ => by simp [transform_sym]
  | ⟨.EpsG, _⟩ => by simp [transform_sym]
  | ⟨.SeqG syms, _⟩ => by
    have IH : ∀ a ∈ syms, transform_sym (base_transformer (m := m)) a = pure a := fun a ha => transform_sym_base a
    simp [transform_sym]
    rw [mapM_pure_of_mem IH]
    simp
  | ⟨.AltG syms, _⟩ => by
    have IH : ∀ a ∈ syms, transform_sym (base_transformer (m := m)) a = pure a := fun a ha => transform_sym_base a
    simp [transform_sym]
    rw [mapM_pure_of_mem IH]
    simp
  | ⟨.RangeG s1 s2, _⟩ => by simp [transform_sym, transform_sym_base s1, transform_sym_base s2]
  | ⟨.IterG s1 ie, _⟩ => by simp [transform_sym, transform_sym_base s1, transform_iterexp_base ie]
  | ⟨.AttrG e s1, _⟩ => by simp [transform_sym, transform_sym_base s1, transform_exp_base e]
termination_by s => sizeOf s
end



theorem transform_param_base : ∀ p : Param, transform_param (base_transformer (m := m)) p = pure p
  | ⟨.ExpP id typ, at_⟩ => by simp [transform_param, transform_typ_base typ]
  | ⟨.TypP id, at_⟩ => by simp [transform_param]
  | ⟨.DefP id params typ, at_⟩ => by
    have IH : ∀ p ∈ params, transform_param (base_transformer (m := m)) p = pure p :=
      fun p hp => transform_param_base p
    simp [transform_param, transform_typ_base typ, mapM_pure_of_mem IH]
  | ⟨.GramP id params typ, at_⟩ => by
    have IH : ∀ p ∈ params, transform_param (base_transformer (m := m)) p = pure p :=
      fun p hp => transform_param_base p
    simp [transform_param, transform_typ_base typ, mapM_pure_of_mem IH]
termination_by p => sizeOf p

mutual
theorem transform_prem_base : ∀ p : Prem, transform_prem (base_transformer (m := m)) p = pure p
  | ⟨it, at_⟩ => by
    have h := transform_prem'_base it
    simp [transform_prem, h]
termination_by p => sizeOf p
theorem transform_prem'_base : ∀ it : Prem', transform_prem' (base_transformer (m := m)) it = pure it
  | .RulePr id args op e => by
    have IH : ∀ a ∈ args, transform_arg (base_transformer (m := m)) a = pure a := fun a ha => transform_arg_base a
    simp [transform_prem', transform_exp_base e, mapM_pure_of_mem IH]
  | .IfPr e => by simp [transform_prem', transform_exp_base e]
  | .LetPr quants e1 e2 => by
    have IH : ∀ q ∈ quants, transform_param (base_transformer (m := m)) q = pure q := fun q _ => transform_param_base q
    simp [transform_prem', transform_exp_base e1, transform_exp_base e2, mapM_pure_of_mem IH]
  | .ElsePr => by simp [transform_prem']
  | .IterPr p ie => by simp [transform_prem', transform_prem_base p, transform_iterexp_base ie]
  | .NegPr p => by simp [transform_prem', transform_prem_base p]
termination_by it => sizeOf it
end

theorem transform_prems_base (ps : List Prem) :
    ps.mapM (transform_prem (base_transformer (m := m))) = pure ps :=
  mapM_pure_of_mem (fun p _ => transform_prem_base p)
theorem transform_params_base (ps : List Param) :
    ps.mapM (transform_param (base_transformer (m := m))) = pure ps :=
  mapM_pure_of_mem (fun p _ => transform_param_base p)
theorem transform_args_base (ps : List Arg) :
    ps.mapM (transform_arg (base_transformer (m := m))) = pure ps :=
  mapM_pure_of_mem (fun p _ => transform_arg_base p)

theorem transform_deftyp_base : ∀ dt : Deftyp, transform_deftyp (base_transformer (m := m)) dt = pure dt
  | ⟨.AliasT typ, at_⟩ => by simp [transform_deftyp, transform_typ_base typ]
  | ⟨.StructT tfs, at_⟩ => by
    simp only [transform_deftyp]
    rw [mapM_pure_of_mem]
    · simp
    · rintro ⟨a, ⟨typ, quants, prems⟩, hints⟩ _
      simp [transform_prems_base, transform_params_base, transform_typ_base]
  | ⟨.VariantT tcs, at_⟩ => by
    simp only [transform_deftyp]
    rw [mapM_pure_of_mem]
    · simp
    · rintro ⟨a, ⟨typ, quants, prems⟩, hints⟩ _
      simp [transform_prems_base, transform_params_base, transform_typ_base]

theorem transform_clause_base : ∀ c : Clause, transform_clause (base_transformer (m := m)) c = pure c
  | ⟨.DefD quants args exp prems, at_⟩ => by
    simp [transform_clause, transform_prems_base, transform_args_base, transform_params_base, transform_exp_base]

theorem transform_rule_base : ∀ r : Rule, transform_rule (base_transformer (m := m)) r = pure r
  | ⟨.RuleD id quants mx exp prems, at_⟩ => by
    simp [transform_rule, transform_prems_base, transform_params_base, transform_exp_base]

theorem transform_inst_base : ∀ i : Inst, transform_inst (base_transformer (m := m)) i = pure i
  | ⟨.InstD quants args dt, at_⟩ => by
    simp [transform_inst, transform_args_base, transform_params_base, transform_deftyp_base]

theorem transform_prod_base : ∀ p : Prod, transform_prod (base_transformer (m := m)) p = pure p
  | ⟨.ProdD quants sym exp prems, at_⟩ => by
    simp [transform_prod, transform_prems_base, transform_params_base, transform_exp_base, transform_sym_base]

/-- The base transformer is the identity (in every lawful monad, in particular in `Id`), for every
`transform_types_of_exp = true` traversal. OCaml: `transform_def base_transformer = Fun.id`. -/
theorem transform_def_base : ∀ d : Def, transform_def (base_transformer (m := m)) d = pure d
  | ⟨.TypD id params insts, at_⟩ => by
    have h : insts.mapM (transform_inst (base_transformer (m := m))) = pure insts :=
      mapM_pure_of_mem (fun p _ => transform_inst_base p)
    simp [transform_def, h, transform_params_base]
  | ⟨.RelD id params mx typ rules, at_⟩ => by
    have h : rules.mapM (transform_rule (base_transformer (m := m))) = pure rules :=
      mapM_pure_of_mem (fun p _ => transform_rule_base p)
    simp [transform_def, h, transform_params_base, transform_typ_base]
  | ⟨.DecD id params typ clauses, at_⟩ => by
    have h : clauses.mapM (transform_clause (base_transformer (m := m))) = pure clauses :=
      mapM_pure_of_mem (fun p _ => transform_clause_base p)
    simp [transform_def, h, transform_params_base, transform_typ_base]
  | ⟨.GramD id params typ prods, at_⟩ => by
    have h : prods.mapM (transform_prod (base_transformer (m := m))) = pure prods :=
      mapM_pure_of_mem (fun p _ => transform_prod_base p)
    simp [transform_def, h, transform_params_base, transform_typ_base]
  | ⟨.RecD defs, at_⟩ => by
    have IH : ∀ d ∈ defs, transform_def (base_transformer (m := m)) d = pure d := fun d _ => transform_def_base d
    simp [transform_def, mapM_pure_of_mem IH]
  | ⟨.HintD _, _⟩ => by simp [transform_def]
termination_by d => sizeOf d



/-! ### Base collectors return `default` (when `compose default default = default`) -/

section BaseCollector
variable {α : Type} {d : α} {comp : α → α → α}

@[simp] theorem base_collector_default : (base_collector (m := m) d comp).default = d := rfl
@[simp] theorem base_collector_compose : (base_collector (m := m) d comp).compose = comp := rfl
@[simp] theorem base_collector_exp : (base_collector (m := m) d comp).collect_exp = no_collect d := rfl
@[simp] theorem base_collector_path : (base_collector (m := m) d comp).collect_path = no_collect d := rfl
@[simp] theorem base_collector_quant : (base_collector (m := m) d comp).collect_quant = no_collect d := rfl
@[simp] theorem base_collector_prem : (base_collector (m := m) d comp).collect_prem = no_collect d := rfl
@[simp] theorem base_collector_iterexp : (base_collector (m := m) d comp).collect_iterexp = no_collect d := rfl
@[simp] theorem base_collector_typ : (base_collector (m := m) d comp).collect_typ = no_collect d := rfl
@[simp] theorem base_collector_arg : (base_collector (m := m) d comp).collect_arg = no_collect d := rfl
@[simp] theorem no_collect_eq {β : Type} (x : β) : (no_collect d x : m (α × Bool)) = pure (d, true) := rfl

theorem compose_list_default {β : Type} (c : Collector m α) (hd : c.compose c.default c.default = c.default)
    (f : β → m α) (xs : List β) (hf : ∀ x ∈ xs, f x = pure c.default) :
    compose_list c f xs = pure c.default := by
  induction xs with
  | nil => simp [compose_list]
  | cons x xs ih =>
    have := ih (fun y hy => hf y (by simp [hy]))
    simp [compose_list] at this ⊢
    simp [this, hf x (by simp), hd]

theorem compose_list_attach_base (hd : comp d d = d) {β : Type} {xs : List β} (f : {x // x ∈ xs} → m α)
    (hf : ∀ x (hx : x ∈ xs), f ⟨x, hx⟩ = pure d) :
    compose_list (base_collector (m := m) d comp) f xs.attach = pure d :=
  compose_list_default _ hd f xs.attach (fun y _ => hf y.1 y.2)

theorem compose_list_base (hd : comp d d = d) {β : Type} (f : β → m α) (xs : List β)
    (hf : ∀ x ∈ xs, f x = pure d) :
    compose_list (base_collector (m := m) d comp) f xs = pure d :=
  compose_list_default _ hd f xs hf

variable (hd : comp d d = d)
include hd

mutual
theorem collect_typ_base : ∀ typ : Typ, collect_typ (base_collector (m := m) d comp) typ = pure d
  | ⟨it, at_⟩ => by
    have h := collect_typ'_base it
    simp [collect_typ, h, hd]
termination_by typ => sizeOf typ
theorem collect_typ'_base : ∀ it : Typ', collect_typ' (base_collector (m := m) d comp) it = pure d
  | .VarT _ args => by
    rw [collect_typ', compose_list_attach_base hd]
    intro a _; exact collect_arg_base a
  | .IterT typ iter => by simp [collect_typ', collect_typ_base typ, collect_iter_base iter, hd]
  | .TupT idtyps => by
    rw [collect_typ', compose_list_attach_base hd]
    intro x _; exact collect_typ_base x.2
  | .BoolT => by simp [collect_typ']
  | .NumT _ => by simp [collect_typ']
  | .TextT => by simp [collect_typ']
termination_by it => sizeOf it
theorem collect_exp_base : ∀ e : Exp, collect_exp (base_collector (m := m) d comp) e = pure d
  | ⟨it, at_, note⟩ => by
    have h := collect_exp'_base it
    simp [collect_exp, h, hd]
termination_by e => sizeOf e
theorem collect_exp'_base : ∀ it : Exp', collect_exp' (base_collector (m := m) d comp) it = pure d
  | .VarE _ | .BoolE _ | .NumE _ | .OptE none | .TextE _ => by simp [collect_exp']
  | .CvtE e1 _ _ | .DotE e1 _ | .LenE e1 | .ProjE e1 _ | .UncaseE e1 _ | .OptE (some e1)
  | .TheE e1 | .LiftE e1 | .CaseE _ e1 _ | .UnE _ _ e1 => by
    simp [collect_exp', collect_exp_base e1]
  | .BinE _ _ e1 e2 | .CmpE _ _ e1 e2 | .CompE e1 e2 | .CatE e1 e2 | .MemE e1 e2 | .IdxE e1 e2 => by
    simp [collect_exp', collect_exp_base e1, collect_exp_base e2, hd]
  | .IfE e1 e2 e3 | .SliceE e1 e2 e3 => by
    simp [collect_exp', collect_exp_base e1, collect_exp_base e2, collect_exp_base e3, hd]
  | .UpdE e1 p e2 | .ExtE e1 p e2 => by
    simp [collect_exp', collect_exp_base e1, collect_path_base p, collect_exp_base e2, hd]
  | .StrE efs _ => by
    rw [collect_exp', compose_list_attach_base hd]
    intro x _; exact collect_exp_base x.2
  | .ListE es | .TupE es => by
    rw [collect_exp', compose_list_attach_base hd]
    intro x _; exact collect_exp_base x
  | .CallE _ as1 => by
    rw [collect_exp', compose_list_attach_base hd]
    intro x _; exact collect_arg_base x
  | .IterE e1 iter => by simp [collect_exp', collect_exp_base e1, collect_iterexp_base iter, hd]
  | .SubE e1 t1 t2 => by
    simp [collect_exp', collect_exp_base e1, collect_typ_base t1, collect_typ_base t2, hd]
termination_by it => sizeOf it
theorem collect_iter_base : ∀ iter : Iter, collect_iter (base_collector (m := m) d comp) iter = pure d
  | .Opt => by simp [collect_iter]
  | .List => by simp [collect_iter]
  | .List1 => by simp [collect_iter]
  | .ListN e _ => by simp [collect_iter, collect_exp_base e]
termination_by iter => sizeOf iter
theorem collect_iterexp_base : ∀ ie : Iterexp, collect_iterexp (base_collector (m := m) d comp) ie = pure d
  | (iter, ides) => by
    have h : compose_list (base_collector (m := m) d comp) (fun ⟨ide, _⟩ => collect_exp (base_collector (m := m) d comp) ide.2) ides.attach = pure d := by
      apply compose_list_attach_base hd
      intro x _; exact collect_exp_base x.2
    simp [collect_iterexp, h, collect_iter_base iter, hd]
termination_by ie => sizeOf ie
theorem collect_path_base : ∀ p : Path, collect_path (base_collector (m := m) d comp) p = pure d
  | ⟨it, at_, note⟩ => by
    have h := collect_path'_base it
    simp [collect_path, h, hd]
termination_by p => sizeOf p
theorem collect_path'_base : ∀ it : Path', collect_path' (base_collector (m := m) d comp) it = pure d
  | .RootP => by simp [collect_path']
  | .DotP p _ => by simp [collect_path', collect_path_base p]
  | .IdxP p e => by simp [collect_path', collect_path_base p, collect_exp_base e, hd]
  | .SliceP p e1 e2 => by
    simp [collect_path', collect_path_base p, collect_exp_base e1, collect_exp_base e2, hd]
termination_by it => sizeOf it
theorem collect_arg_base : ∀ a : Arg, collect_arg (base_collector (m := m) d comp) a = pure d
  | ⟨it, at_⟩ => by
    have h := collect_arg'_base it
    simp [collect_arg, h, hd]
termination_by a => sizeOf a
theorem collect_arg'_base : ∀ it : Arg', collect_arg' (base_collector (m := m) d comp) it = pure d
  | .ExpA e => by simp [collect_arg', collect_exp_base e]
  | .TypA t => by simp [collect_arg', collect_typ_base t]
  | .DefA _ => by simp [collect_arg']
  | .GramA g => by simp [collect_arg', collect_sym_base g]
termination_by it => sizeOf it
theorem collect_sym_base : ∀ s : Sym, collect_sym (base_collector (m := m) d comp) s = pure d
  | ⟨.VarG _ args, _⟩ => by
    rw [collect_sym, compose_list_attach_base hd]
    intro x _; exact collect_arg_base x
  | ⟨.NumG _, _⟩ | ⟨.TextG _, _⟩ | ⟨.EpsG, _⟩ => by simp [collect_sym]
  | ⟨.SeqG syms, _⟩ | ⟨.AltG syms, _⟩ => by
    rw [collect_sym, compose_list_attach_base hd]
    intro x _; exact collect_sym_base x
  | ⟨.RangeG s1 s2, _⟩ => by simp [collect_sym, collect_sym_base s1, collect_sym_base s2, hd]
  | ⟨.IterG s1 ie, _⟩ => by simp [collect_sym, collect_sym_base s1, collect_iterexp_base ie, hd]
  | ⟨.AttrG e s1, _⟩ => by simp [collect_sym, collect_sym_base s1, collect_exp_base e, hd]
termination_by s => sizeOf s
end



theorem collect_param_base : ∀ p : Param, collect_param (base_collector (m := m) d comp) p = pure d
  | ⟨.ExpP _ typ, _⟩ => by simp [collect_param, collect_typ_base hd typ]
  | ⟨.TypP _, _⟩ => by simp [collect_param]
  | ⟨.DefP _ params typ, _⟩ | ⟨.GramP _ params typ, _⟩ => by
    rw [collect_param]
    simp only [collect_typ_base hd typ, pure_bind]
    rw [compose_list_attach_base hd]
    · simp [hd]
    · intro x _; exact collect_param_base x
termination_by p => sizeOf p

mutual
theorem collect_prem_base : ∀ p : Prem, collect_prem (base_collector (m := m) d comp) p = pure d
  | ⟨it, at_⟩ => by
    have h := collect_prem'_base it
    simp [collect_prem, h, hd]
termination_by p => sizeOf p
theorem collect_prem'_base : ∀ it : Prem', collect_prem' (base_collector (m := m) d comp) it = pure d
  | .RulePr _ args _ e => by
    rw [collect_prem']
    simp only [collect_exp_base hd e, pure_bind]
    rw [compose_list_attach_base hd]
    · simp [hd]
    · intro x _; exact collect_arg_base hd x
  | .IfPr e => by simp [collect_prem', collect_exp_base hd e]
  | .LetPr quants e1 e2 => by
    rw [collect_prem']
    simp only [collect_exp_base hd e1, collect_exp_base hd e2, pure_bind]
    rw [compose_list_attach_base hd]
    · simp [hd]
    · intro x _; exact collect_param_base hd x
  | .ElsePr => by simp [collect_prem']
  | .IterPr p ie => by simp [collect_prem', collect_prem_base p, collect_iterexp_base hd ie, hd]
  | .NegPr p => by simp [collect_prem', collect_prem_base p]
termination_by it => sizeOf it
end

theorem collect_quant_base (q : Quant) : collect_quant (base_collector (m := m) d comp) q = pure d := by
  simp [collect_quant, collect_param_base hd q, hd]

theorem collect_prems_base (ps : List Prem) :
    compose_list (base_collector (m := m) d comp) (collect_prem (base_collector (m := m) d comp)) ps = pure d :=
  compose_list_base hd _ _ (fun p _ => collect_prem_base hd p)
theorem collect_params_base (ps : List Param) :
    compose_list (base_collector (m := m) d comp) (collect_param (base_collector (m := m) d comp)) ps = pure d :=
  compose_list_base hd _ _ (fun p _ => collect_param_base hd p)
theorem collect_args_base (ps : List Arg) :
    compose_list (base_collector (m := m) d comp) (collect_arg (base_collector (m := m) d comp)) ps = pure d :=
  compose_list_base hd _ _ (fun p _ => collect_arg_base hd p)

theorem collect_deftyp_base : ∀ dt : Deftyp, collect_deftyp (base_collector (m := m) d comp) dt = pure d
  | ⟨.AliasT typ, _⟩ => by simp [collect_deftyp, collect_typ_base hd typ]
  | ⟨.StructT tfs, _⟩ => by
    rw [collect_deftyp]
    apply compose_list_base hd
    rintro ⟨a, ⟨typ, quants, prems⟩, hints⟩ _
    simp [collect_prems_base hd, collect_params_base hd, collect_typ_base hd, hd]
  | ⟨.VariantT tcs, _⟩ => by
    rw [collect_deftyp]
    apply compose_list_base hd
    rintro ⟨a, ⟨typ, quants, prems⟩, hints⟩ _
    simp [collect_prems_base hd, collect_params_base hd, collect_typ_base hd, hd]

theorem collect_clause_base : ∀ c : Clause, collect_clause (base_collector (m := m) d comp) c = pure d
  | ⟨.DefD quants args exp prems, _⟩ => by
    simp [collect_clause, collect_prems_base hd, collect_args_base hd, collect_params_base hd,
      collect_exp_base hd, hd]

theorem collect_rule_base : ∀ r : Rule, collect_rule (base_collector (m := m) d comp) r = pure d
  | ⟨.RuleD _ quants _ exp prems, _⟩ => by
    simp [collect_rule, collect_prems_base hd, collect_params_base hd, collect_exp_base hd, hd]

theorem collect_inst_base : ∀ i : Inst, collect_inst (base_collector (m := m) d comp) i = pure d
  | ⟨.InstD quants args dt, _⟩ => by
    simp [collect_inst, collect_args_base hd, collect_params_base hd, collect_deftyp_base hd, hd]

theorem collect_prod_base : ∀ p : Prod, collect_prod (base_collector (m := m) d comp) p = pure d
  | ⟨.ProdD quants sym exp prems, _⟩ => by
    simp [collect_prod, collect_prems_base hd, collect_params_base hd, collect_exp_base hd,
      collect_sym_base hd, hd]

/-- A collector whose hooks are all `no_collect default` returns `default` on every definition, provided
`compose default default = default` (OCaml: `collect_def (base_collector default compose) d = default`). -/
theorem collect_def_base : ∀ dd : Def, collect_def (base_collector (m := m) d comp) dd = pure d
  | ⟨.TypD _ params insts, _⟩ => by
    simp [collect_def, collect_params_base hd, compose_list_base hd _ insts (fun i _ => collect_inst_base hd i), hd]
  | ⟨.RelD _ params _ typ rules, _⟩ => by
    simp [collect_def, collect_params_base hd, collect_typ_base hd,
      compose_list_base hd _ rules (fun i _ => collect_rule_base hd i), hd]
  | ⟨.DecD _ params typ clauses, _⟩ => by
    simp [collect_def, collect_params_base hd, collect_typ_base hd,
      compose_list_base hd _ clauses (fun i _ => collect_clause_base hd i), hd]
  | ⟨.GramD _ params typ prods, _⟩ => by
    simp [collect_def, collect_params_base hd, collect_typ_base hd,
      compose_list_base hd _ prods (fun i _ => collect_prod_base hd i), hd]
  | ⟨.RecD defs, _⟩ => by
    rw [collect_def]
    apply compose_list_attach_base hd
    intro x _; exact collect_def_base x
  | ⟨.HintD _, _⟩ => by simp [collect_def]
termination_by dd => sizeOf dd

end BaseCollector

/-- OCaml: `collect_def exists_base_checker d = false`. -/
theorem collect_def_exists_base (d : Def) : collect_def (exists_base_checker (m := m)) d = pure false :=
  collect_def_base (d := false) (comp := (· || ·)) rfl d

/-- OCaml: `collect_def forall_base_checker d = true`. -/
theorem collect_def_forall_base (d : Def) : collect_def (forall_base_checker (m := m)) d = pure true :=
  collect_def_base (d := true) (comp := (· && ·)) rfl d

/-- `compose_list` of the empty list is `default` (OCaml: `List.fold_right f [] default`). -/
theorem compose_list_nil {β : Type} (c : Collector m α) (f : β → m α) : compose_list c f [] = pure c.default := by
  simp [compose_list]

end Sanity
end SpecTec.Il.Walk
