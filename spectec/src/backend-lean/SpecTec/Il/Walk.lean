/-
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
  the hook answers `continue = false` (walk.ml:263-286), `a $@ b $@ c` is `compose (compose a b) c` evaluated right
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
import SpecTec.Il.AstBEq
import SpecTec.Util.Wf

namespace SpecTec.Il.Walk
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

end Collect

end SpecTec.Il.Walk
