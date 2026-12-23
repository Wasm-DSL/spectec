/-
Traversals of the IL for the backend: the transformers and collectors of OCaml `Il.Walk` (`spectec/src/il/walk.ml`;
used by `Backend.lean` and `Whole_file_analyses.lean`; namespace `SpecTec.Il.Walk`) and the visitors of OCaml
`Il.Iter` (`spectec/src/il/iter.ml`; used by `Whole_file_analyses.lean`; namespace `SpecTec.Il.Iter`), ported with
the OCaml order of visits and effects.
-/
import SpecTec.Backend.Lean.Util

/-! # Transformers and collectors (OCaml `Il.Walk`)

Port of `spectec/src/il/walk.ml` (generic IL transformer and collector, used by most middle-end passes and by the
Lean / Rocq / Isabelle backends).

The OCaml definitions that spectec-lean uses are ported (clause order kept): `base_transformer`, `transform_exp`,
`transform_prem` and the collectors; the others and the sanity lemmas are pruned (see commit 5988846b5).

Design (all deviations are representation choices; behaviour and effect order are the OCaml ones):
* `transformer` becomes `Transformer m`, a record of MONADIC hooks (`Exp → m Exp`, `id → m id`, ...) plus the flag
  `transform_types_of_exp`.  Pure clients use `m := Id` (`Id.run (transform_exp t e)`), effectful clients (patSimp,
  totalize, improveids) an effect monad of their own (`ResultS σ`, ...).  The traversal sequences the effects EXACTLY
  in OCaml's order: constructor / tuple / record arguments right to left, `List.map` left to right, then (for
  `exp` and `path`) the note, then the node hook on the REBUILT node.  Each clause says which child is first.
* `'a collector` becomes `Collector m α` with monadic hooks `Exp → m (α × Bool)`; `default` and `compose` stay
  pure.  Pure clients use `m := Id`.  The children are computed EAGERLY and BEFORE the node's own hook, also when
  the hook answers `continue = false`, `a $@ b $@ c` is `compose (compose a b) c` evaluated right
  to left, `compose_list` is `List.fold_right` (last element first).  Results are therefore identical for pure
  hooks, and the hook-call order is the OCaml one for effectful ones.
* The functions are generic in `[Monad m]` only. Lists are traversed with `xs.attach.mapM (fun ⟨x, _⟩ => ...)`
  (not plain `xs.mapM`): Lean's `wf_preprocess` rule for `List.mapM` does not fire for a generic monad variable
  (the `LawfulMonad m` instance is not found under the pre-definition binders), so the membership proof that
  well-founded recursion needs is supplied by `attach`.
* Helper functions with a prime (`transform_exp'`, `collect_exp'`, ...) are the `match e.it with ...` of the OCaml
  `let it = match ... in` (no OCaml counterpart): `transform_exp ⟨it, at_, note⟩` = hook after `transform_exp' it`
  and the note.  Lean needs definition before use, so the OCaml `let rec ... and ...` chain is split into the
  strongly connected components of `Il/Ast.lean`: {iter, typ, exp, path, sym, arg}, then param, prem, then the
  non-recursive clause / rule (collectors only).
* NOT PORTED: `let id = Fun.id` (the unused-by-Lean identity; base hooks are `pure`).
-/

namespace SpecTec.Il.Walk
open SpecTec.Il.Ast

/-! ## Base traversal -/

/-- OCaml: `type transformer`, with monadic hooks. -/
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

/-- OCaml: `base_transformer`: every hook is the identity (`Fun.id`, here `pure`). -/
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

/-- OCaml: `transform_typ`. Order: children, then the hook on the rebuilt node. -/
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

/-- OCaml: `transform_exp`. Order: children, then the note (only if `transform_types_of_exp`),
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
    -- OCaml bug-compatible: the two types `t1`, `t2` are NOT transformed
    let e1' ← transform_exp t e1
    pure (.SubE e1' t1 t2)
  | .IfE e1 e2 e3 => do
    let e3' ← transform_exp t e3
    let e2' ← transform_exp t e2
    let e1' ← transform_exp t e1
    pure (.IfE e1' e2' e3')
termination_by it => sizeOf it

/-- OCaml: `transform_iter`. No node hook. -/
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

/-- OCaml: `transform_iterexp`. Order: the binder list (per pair: exp, then id), the iter, the hook. -/
def transform_iterexp (t : Transformer m) : Iterexp → m Iterexp
  | (iter, ides) => do
    let ides' ← ides.attach.mapM (fun ⟨ide, _⟩ => do
      let e' ← transform_exp t ide.2
      let id' ← t.transform_var_id ide.1
      pure (id', e'))
    let iter' ← transform_iter t iter
    t.transform_iterexp (iter', ides')
termination_by ie => sizeOf ie

/-- OCaml: `transform_path`. The note is ALWAYS transformed (independently of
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

/-- OCaml: `transform_arg`. -/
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

/-- OCaml: `transform_sym`. No node hook. -/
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

/-- OCaml: `transform_param`. No node hook. -/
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

/-- OCaml: `transform_prem`. -/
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

end Transform

/-! ## Collection traversal -/

/-- OCaml: `type 'a collector`, with monadic hooks (`default` and `compose` stay pure). -/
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

/-- OCaml: `no_collect default = fun _ -> (default, true)`. -/
def no_collect {m : Type → Type} [Monad m] {α β : Type} (default : α) : β → m (α × Bool) :=
  fun _ => pure (default, true)

/-- OCaml: `base_collector default compose`. -/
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

/-- OCaml: `compose_list c f traverse_list = List.fold_right (fun v acc -> c.compose (f v) acc) traverse_list c.default`.
`f` is applied to the LAST element first (OCaml's `fold_right` computes `acc` before `f v`).
In the traversals below it is called on `xs.attach` (with a function on the subtype), so that the recursive calls
see `x ∈ xs` for the termination proof; this does not change the order of anything. -/
def compose_list {β : Type} (c : Collector m α) (f : β → m α) (xs : List β) : m α :=
  xs.foldrM (fun v acc => do
    let r ← f v
    pure (c.compose r acc)) c.default

mutual

/-- OCaml: `collect_typ`. Children first (eagerly), then the hook; result `res $@ children`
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

/-- OCaml: `collect_exp`. Notes are never traversed. -/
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

/-- OCaml: `collect_iter`. No hook. -/
def collect_iter (c : Collector m α) : Iter → m α
  | .ListN exp _ => collect_exp c exp
  | _ => pure c.default
termination_by iter => sizeOf iter

/-- OCaml: `collect_iterexp`. -/
def collect_iterexp (c : Collector m α) : Iterexp → m α
  | (iter, ides) => do
    let r2 ← compose_list c (fun ⟨ide, _⟩ => collect_exp c ide.2) ides.attach
    let r1 ← collect_iter c iter
    let (res, continue_) ← c.collect_iterexp (iter, ides)
    pure (c.compose res (if continue_ then c.compose r1 r2 else c.default))
termination_by ie => sizeOf ie

/-- OCaml: `collect_path`. -/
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

/-- OCaml: `collect_arg`. `DefA` collects `default`. -/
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

/-- OCaml: `collect_sym`. No hook. -/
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

/-- OCaml: `collect_param`. No hook (the `collect_quant` hook is NOT consulted here). -/
def collect_param (c : Collector m α) : Param → m α
  | ⟨.ExpP _ typ, _⟩ => collect_typ c typ
  | ⟨.TypP _, _⟩ => pure c.default
  | ⟨.DefP _ params typ, _⟩ | ⟨.GramP _ params typ, _⟩ => do
    let r2 ← collect_typ c typ
    let r1 ← compose_list c (fun ⟨p, _⟩ => collect_param c p) params.attach
    pure (c.compose r1 r2)
termination_by p => sizeOf p

mutual

/-- OCaml: `collect_prem`. Quants of `LetPr` go through `collect_param`. -/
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

/-- OCaml: `collect_clause`. -/
def collect_clause (c : Collector m α) : Clause → m α
  | ⟨.DefD quants args exp prems, _⟩ => do
    let r4 ← compose_list c (collect_prem c) prems
    let r3 ← collect_exp c exp
    let r2 ← compose_list c (collect_arg c) args
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose (c.compose r1 r2) r3) r4)

/-- OCaml: `collect_rule`. -/
def collect_rule (c : Collector m α) : Rule → m α
  | ⟨.RuleD _ quants _ exp prems, _⟩ => do
    let r3 ← compose_list c (collect_prem c) prems
    let r2 ← collect_exp c exp
    let r1 ← compose_list c (collect_param c) quants
    pure (c.compose (c.compose r1 r2) r3)

end Collect

end SpecTec.Il.Walk

/-! # Visitors (OCaml `Il.Iter`)

Port of `spectec/src/il/iter.ml` (the visitor functor of the IL: `Iter.Arg`, `Iter.Skip`, `Iter.Make`).

The OCaml definitions that spectec-lean uses are ported (clause order and visiting order kept); the others and the
sanity lemmas are pruned (see commit 5988846b5).
Clients in the OCaml: `frontend/elab.ml` (quantifier inference: the order of the inferred binders is the visiting
order), `middlend/{elsesimp,uncaseremoval,deftorel}.ml` and the Lean backend's `whole_file_analyses.ml`.

Design (representation choices; behaviour and effect order are the OCaml ones):
* `module type Arg` (with its abstract `type scope`) is the structure `Arg m σ`: a record of MONADIC hooks
  (`Exp → m Unit`, `Ident → Typ → m σ`, …) in an arbitrary monad `m`, `σ` being the scope type.  The OCaml hooks
  mutate refs captured by the first-class module; here the monad `m` (`ResultS τ`, `StateM τ`, …) carries that
  state.  `module Skip` is `Skip m : Arg m Unit` (all hooks `pure ()`); a client that overrides the scope type
  (OCaml: `include Skip` followed by a new `type scope`) uses `Skip.scoped`.
* `module Make(X : Arg)` is "all functions take the visitor `X` as first argument": `exp X e`, `typ X t`, …  The
  functions are generic in `[Monad m] [MonadExcept Exn m]`; the only exception raised by the traversal is
  `assert false` of `iter (ListN _)` (reachable only through an `IterT (_, ListN _)` in a visited type).
* Visit order: node hook first (`visit_typ`, `visit_exp`, …), then the children strictly left to right.  Notes
  (`exp.note`, `path.note`) are never visited.  `param` has no node hook; `inst`, `rule`, `clause`, `prod`, `hintdef`
  have none either; `def` has `visit_def`.
* OCaml's `iterexp : 'a. ('a -> unit) -> 'a -> _ -> unit` (polymorphic in the body) is split into three non-recursive
  / structurally recursive pieces so that the traversal stays structural:
    `iterexp_enter`  (the scopes are entered; OCaml `old_scopes = List.map …`),
    <body>           (the caller visits the body: `exp X e1` / `sym X g1` / `prem X pr1`),
    `iterexp_exit`   (binder ids, then scopes left in reverse order),
    `iterexp_tail`   (the `ListN` length expression and the domain expressions).
* `typ ?quants ?prems t` visits `params quants; list prem prems` at the END of a `TupT` (only).  `params` and `prem`
  are not in the strongly connected component of `typ` in the Lean AST, so the knot function `typ_k k t` takes the
  continuation `k : m Unit` that does this (= `params X quants *> prems X prems`); `typ X t` is `typ_k X (pure ())`
  and `typ_qp X quants prems t` is the OCaml `typ ~quants ~prems t`.  `k` is only used by the clause `TupT []` (the
  clause `TupT ((x, t)::xts)` of the OCaml recurses on the freshly built tail `TupT xts $ t.at`, which is the
  structural helper `typ_tup`), and it is dropped by every other clause (OCaml: quants/prems are not passed to
  `VarT`, `IterT` components … : they are silently lost for any non-`TupT` field / case type).
* Names: `def` is a Lean keyword (`def_`), the structure `Arg` shadows `SpecTec.Il.Ast.Arg` inside this namespace
  (the IL argument type is written `Ast.Arg`).
* `bool`, `num`, `text`, `unop`, `binop`, `cmpop`, `numtyp`, `optyp` are no-ops (`pure ()`); `num (`Nat (Z.of_int n))` of `NumG`
  builds a value that is ignored.
* Lists of AST nodes inside `exp` / `sym` are traversed with `xs.attach.forM (fun ⟨x, _⟩ => …)` so that well-founded recursion sees `x ∈ xs` (see
  `Il.Walk` above).
-/

namespace SpecTec.Il.Iter
open SpecTec.Util.Error
open SpecTec.Il

/-- OCaml: `module type Arg`: the hooks of a visitor, monadic in `m`; `σ` is `type scope`. -/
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

/-- OCaml: `module Skip`, generalised to any scope type: all hooks do nothing (`pure ()`);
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

/-- OCaml: `module Skip`: `type scope = unit`, every hook does nothing. -/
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

/-- OCaml: `iter`. `ListN` is `assert false` (iter.ml:100, column 15). -/
def iter : Ast.Iter → m Unit
  | .Opt | .List | .List1 => pure ()
  | .ListN _ _ => assert_false "src/il/iter.ml:100:15"

/-- OCaml: the first half of `iterexp`: the binders `xts` = the `ListN` index (typed `nat`, at the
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

/-- OCaml: the middle of `iterexp`, after the body: the index id, the binder ids, then the scopes
left in reverse order (`List.iter2` over the reversed lists; both have the length of `xts`). -/
def iterexp_exit (ie : Ast.Iterexp) (xts : List (Ast.Ident × Ast.Typ)) (old_scopes : List σ) : m Unit := do
  match ie.1 with
  | .ListN _ (some x) => varid X x
  | _ => pure ()
  ie.2.forM (fun xe => varid X xe.1)
  (xts.reverse.zip old_scopes.reverse).forM (fun p => X.scope_exit p.1.1 p.2)

/-! ### Types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual

/-- OCaml: `typ ?quants ?prems t`, the knot version: `k` is `params quants; list prem prems`, run at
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

/-- OCaml: `exp`. -/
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

/-- OCaml: the part of `iterexp` after the scopes are left: `opt exp eo; list (pair ignore exp) xes`
(no OCaml counterpart as a function; it needs `exp`, hence lives in the knot). -/
def iterexp_tail : Ast.Iterexp → m Unit
  | (it, xes) => do
    match it with
    | .ListN e _ => exp e
    | _ => pure ()
    xes.attach.forM (fun ⟨xe, _⟩ => exp xe.2)
termination_by ie => sizeOf ie

/-- OCaml: `path`. -/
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

/-- OCaml: `sym`. -/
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

/-- OCaml: `arg`. -/
def arg (a : Ast.Arg) : m Unit := do
    X.visit_arg a
    match a with
    | ⟨.ExpA e, _⟩ => exp e
    | ⟨.TypA t, _⟩ => typ_k (pure ()) t
    | ⟨.DefA x, _⟩ => defid X x
    | ⟨.GramA g, _⟩ => sym g
termination_by sizeOf a

/-- OCaml: `args as_ = list arg as_`. -/
def args : List Ast.Arg → m Unit
  | [] => pure ()
  | a :: as_ => do
    arg a
    args as_
termination_by as_ => sizeOf as_

end

/-- OCaml: `typ` with the default `?quants = []` and `?prems = []`. -/
def typ (t : Ast.Typ) : m Unit := typ_k X (pure ()) t

/-! ### Parameters and premises -/

mutual

/-- OCaml: `param`. No node hook. -/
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

/-- OCaml: `params ps = list param ps`. -/
def params : List Ast.Param → m Unit
  | [] => pure ()
  | p :: ps => do
    param p
    params ps
termination_by ps => sizeOf ps

end

mutual

/-- OCaml: `prem`. -/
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

/-- OCaml: `prems prs = list prem prs`. -/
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

/-- OCaml: `typfield`. -/
def typfield : Ast.Typfield → m Unit
  | (at_, (t, quants, prems_), hs) => do
    atom X at_
    typ_qp X quants prems_ t
    hints X hs

/-- OCaml: `typcase`. -/
def typcase : Ast.Typcase → m Unit
  | (op, (t, quants, prems_), hs) => do
    mixop X op
    typ_qp X quants prems_ t
    hints X hs

/-- OCaml: `deftyp`. -/
def deftyp : Ast.Deftyp → m Unit
  | t => do
    X.visit_deftyp t
    match t.it with
    | .AliasT t1 => typ X t1
    | .StructT tfs => tfs.forM (fun tf => typfield X tf)
    | .VariantT tcs => tcs.forM (fun tc => typcase X tc)

/-! ### Definitions -/

/-- OCaml: `hintdef`. No node hook. -/
def hintdef (d : Ast.Hintdef) : m Unit :=
  match d.it with
  | .TypH x hs => do typid X x; hints X hs
  | .RelH x hs => do relid X x; hints X hs
  | .DecH x hs => do defid X x; hints X hs
  | .GramH x hs => do gramid X x; hints X hs
  | .RuleH x _ hs => do relid X x; hints X hs

/-- OCaml: `inst`. -/
def inst (i : Ast.Inst) : m Unit :=
  match i.it with
  | .InstD qs as_ dt => do
    params X qs
    args X as_
    deftyp X dt

/-- OCaml: `rule`. -/
def rule (r : Ast.Rule) : m Unit :=
  match r.it with
  | .RuleD x qs op e prs => do
    ruleid X x
    params X qs
    mixop X op
    exp X e
    prems X prs

/-- OCaml: `clause`. -/
def clause (c : Ast.Clause) : m Unit :=
  match c.it with
  | .DefD qs as_ e prs => do
    params X qs
    args X as_
    exp X e
    prems X prs

/-- OCaml: `prod`. -/
def prod (p : Ast.Prod) : m Unit :=
  match p.it with
  | .ProdD qs g e prs => do
    params X qs
    sym X g
    exp X e
    prems X prs

/-- OCaml: `def`: `visit_def` first (`def` is a Lean keyword: `def_`). -/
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

end SpecTec.Il.Iter
