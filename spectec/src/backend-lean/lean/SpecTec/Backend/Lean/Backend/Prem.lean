/-
Port of `spectec/src/backend-lean/backend.ml`, part 2 of 4: from `make_left_zip` to `append_prems_to_term` (the
`Forall`/`Map`/`OMap` helper definitions, premises, premise lists as propositions / as guarded function bodies).

Effects: as in `Backend/Exp.lean` (`GenM = ResultS Usage`; `used_prem_arities` is `Usage.used_prem_arities`).
OCaml evaluation order is kept where it decides which exception is raised first (comments at each site).

Deviations
* `make_proj` is structural on `n`; OCaml diverges for `n = 0` (it recurses on `n - 1` forever), Lean returns
  `base`. Unreachable: the only caller (`make_forall_def`) passes `n ≥ 2`. Lemma `make_proj_one` / `_last`.
* `create_prem`'s local `create_exp_as_prop` and `create_iter_prem`'s local helpers (`elem_name`, `to_list_if_opt`,
  `elem_typ_of`, `create_iter_data`, `typed_binder`) are top-level functions with the same names; the OCaml record
  types `iter_component_il` / `iter_component_lean` are the structures `Iter_component_il` / `Iter_component_lean`.
* `make_forall_def`/`make_map_def`/`make_omap_def` return `Result Command` because of their `assert (n >= 1)`.
-/
import SpecTec.Backend.Lean.Backend.Exp

namespace SpecTec.Backend.Lean.Backend
open SpecTec.Util.Source SpecTec.Util.Monad SpecTec.Util.Lib
open SpecTec.Util.Error (Exn Result failwith assert_)
open SpecTec.Il.Ast
open SpecTec.Backend.Lean.Lean_ast SpecTec.Backend.Lean.Lean_builder SpecTec.Backend.Lean.Lean_utils
open SpecTec.Backend.Lean.Whole_file_analyses

/-! ## IterPr helpers -/

/-- OCaml: `make_left_zip` (backend.ml:878): `xs |>.zip (ys) |>.zip (zs)`. Only called for n ≥ 2.
`List.fold_left f (List.hd cs) (List.tl cs)`: arguments right to left, so `List.tl` raises first on `[]`. -/
def make_left_zip (collections : List Term) : Result Term :=
  match collections with
  | [] => failwith "tl"
  | c :: cs =>
    pure (cs.foldl (fun acc coll => .FunApp (.RightPipelineField acc (.Ident "zip")) ⟨.Term coll, []⟩) c)

/-- OCaml: `make_proj i n base` (backend.ml:907): the projection for element `i` of a left-nested tuple of depth
`n` rooted at `base` (n=1 → base; i = n-1 → base.2; otherwise proj i (n-1) base.1). -/
def make_proj (i : Nat) : Nat → Term → Term
  | 0, base => base   -- OCaml diverges here (unreachable, see header)
  | 1, base => base
  | n + 2, base =>
    if i = n + 1 then .DotProj base (.Ident "2")
    else make_proj i (n + 1) (.DotProj base (.Ident "1"))

/-- OCaml: `forall_with_arity` (backend.ml:935). -/
def forall_with_arity (n : Nat) : String :=
  if n = 1 then "Forall" else "Forall" ++ subscript_of_int n

-- `used_prem_arities : int list ref` (backend.ml:947): the field `Usage.used_prem_arities`.

/-- The type variable `α₁, α₂, …` of the helper definitions (OCaml: local `type_var`). -/
def type_var (i : Nat) : String := "α" ++ subscript_of_int (i + 1)
/-- The collection variable `xs₁, xs₂, …` of the helper definitions (OCaml: local `coll_var`). -/
def coll_var (i : Nat) : String := "xs" ++ subscript_of_int (i + 1)

/-- OCaml: `make_forall_def n` (backend.ml:954): the `def` of the n-ary `Forall` predicate. -/
def make_forall_def (n : Nat) : Result Command := do
  assert_ (n ≥ 1) "src/backend-lean/backend.ml:955:2"
  let indices := List.range n
  let tuple_var := "t"
  let elem_var := "t_elem"   -- used only for n = 1
  -- P : α₁ → α₂ → … → αN → Prop
  let p_type := indices.foldr (fun i acc => Term.FunType (.Ident (type_var i)) acc) .Prop_
  -- {α₁ α₂ … αN : Type}
  let tvs ← NonEmptyList.from_list_unsafe (indices.map (fun i => _Ident_or_hole.Ident_IOH (type_var i)))
  let type_binder : _Params := .BracketedBinder (.ImplicitParam tvs (.Type_ none))
  -- (P : α₁ → … → αN → Prop)
  let p_binder : _Params := .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "P", []⟩ p_type)
  -- (xs₁ : List α₁) … (xsN : List αN)
  let coll_binders : List _Params := indices.map (fun i =>
    .BracketedBinder (.ExplicitParam ⟨.Ident_IOH (coll_var i), []⟩
      (.FunApp (.Ident "List") ⟨.Term (.Ident (type_var i)), []⟩)))
  let body ←
    if n = 1 then
      pure (Term.BoundedForall elem_var (.Ident (coll_var 0)) (.FunApp (.Ident "P") ⟨.Term (.Ident elem_var), []⟩))
    else do
      let collections := indices.map (fun i => Term.Ident (coll_var i))
      let zipped ← make_left_zip collections
      let proj_args ← NonEmptyList.from_list_unsafe
        (indices.map (fun i => Argument.Term (make_proj i n (.Ident tuple_var))))
      pure (Term.BoundedForall tuple_var zipped (.FunApp (.Ident "P") proj_args))
  pure (.Def (.DefAsgn empty_modifier (forall_with_arity n) ([type_binder, p_binder] ++ coll_binders, some .Prop_) body))

/-- Shared body of `make_map_def` / `make_omap_def` (no OCaml counterpart: the OCaml repeats the code; they differ
only in the container `List` / `Option` and the name). -/
def make_map_like_def (container : String) (name : String) (n : Nat) (loc : String) : Result Command := do
  assert_ (n ≥ 1) loc
  let indices := List.range n
  -- {α₁ ... αN β : Type}
  let tvs ← NonEmptyList.from_list_unsafe
    (indices.map (fun i => _Ident_or_hole.Ident_IOH (type_var i)) ++ [.Ident_IOH "β"])
  let type_binder : _Params := .BracketedBinder (.ImplicitParam tvs (.Type_ none))
  -- f : α₁ → ... → αN → β
  let f_type := indices.foldr (fun i acc => Term.FunType (.Ident (type_var i)) acc) (.Ident "β")
  let f_binder : _Params := .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "f", []⟩ f_type)
  -- (xs₁ : List α₁) … (xsN : List αN)
  let coll_binders : List _Params := indices.map (fun i =>
    .BracketedBinder (.ExplicitParam ⟨.Ident_IOH (coll_var i), []⟩
      (.FunApp (.Ident container) ⟨.Term (.Ident (type_var i)), []⟩)))
  let return_type : Term := .FunApp (.Ident container) ⟨.Term (.Ident "β"), []⟩
  -- body: xs₁.map f |>.ap xs₂ |>.ap xs₃ ...
  let body := indices.tail.foldl
    (fun acc i => Term.FunApp (.RightPipelineField acc (.Ident "ap")) ⟨.Term (.Ident (coll_var i)), []⟩)
    (.FunApp (.RightPipelineField (.Ident (coll_var 0)) (.Ident "map")) ⟨.Term (.Ident "f"), []⟩)
  pure (.Def (.DefAsgn empty_modifier name ([type_binder, f_binder] ++ coll_binders, some return_type) body))

/-- OCaml: `make_map_def n` (backend.ml:1025): `def Map₂ {α₁ α₂ β : Type} (f : α₁ → α₂ → β) (xs₁ : List α₁)
(xs₂ : List α₂) : List β := xs₁.map f |>.ap xs₂`. -/
def make_map_def (n : Nat) : Result Command :=
  make_map_like_def "List" (map_name_of_arity n) n "src/backend-lean/backend.ml:1026:2"

/-- OCaml: `make_omap_def n` (backend.ml:1094): the `Option` analogue of `make_map_def`. -/
def make_omap_def (n : Nat) : Result Command :=
  make_map_like_def "Option" (omap_name_of_arity n) n "src/backend-lean/backend.ml:1095:2"

/-! ## Premises -/

/-- OCaml: the local `create_exp_as_prop` of `create_prem` (backend.ml:1188): `BinE`/`CmpE`/`NotOp` as Props. -/
def create_exp_as_prop (ctx : Ctx) (exp : Exp) : GenM Term :=
  match exp with
  | ⟨.BinE op _ e1 e2, _, _⟩ => do
    let t2 ← create_exp_as_prop ctx e2
    let t1 ← create_exp_as_prop ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (create_binop_prop op) (.Term t2))
  | ⟨.CmpE op _ e1 e2, _, _⟩ => do
    let t2 ← create_exp_as_prop ctx e2
    let t1 ← create_exp_as_prop ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (create_cmpop_prop op) (.Term t2))
  | ⟨.UnE (.bool .NotOp) _ e, _, _⟩ => do
    let t ← create_exp_as_prop ctx e
    pure (.Not t)
  | _ => create_exp ctx exp
termination_by sizeOf exp

/-- OCaml: `type iter_component_il` (backend.ml:1150): one participant of an iterated premise, an iteration variable
and the collection it ranges over, as in the IL (used in `create_iter_prem`). -/
structure Iter_component_il where
  id : SpecTec.Il.Ast.Ident
  exp : Exp

/-- OCaml: `type iter_component_lean` (backend.ml:1154): one participant of an iterated premise in Lean: the binder
name, its type and the (list) term it ranges over. -/
structure Iter_component_lean where
  iteration_variable : String
  iteration_variable_typ : Term
  collection_being_ranged_over : Term

/-- OCaml: the local `elem_name` of `create_iter_prem`: generated name for the iteration target. -/
def elem_name (id : SpecTec.Il.Ast.Ident) : String := id.it ++ "_elem"

/-- OCaml: the local `to_list_if_opt` of `create_iter_prem`: wrap a collection in `Option.toList` for an `Opt`
iteration (`opt_exp : Option α` becomes `Option.toList opt_exp : List α`). -/
def to_list_if_opt (iter_variant : Iter) (t : Term) : Term :=
  match iter_variant with
  | .Opt => .FunApp (.DotProj (.Ident "Option") (.Ident "toList")) ⟨.Term t, []⟩
  | _ => t

/-- OCaml: the local `elem_typ_of` of `create_iter_prem`: every real collection's IL type annotation is
`IterT (elem_typ, _)`; its element type as a Lean type. -/
def elem_typ_of (e : Exp) : Result Term :=
  match e.note with
  | ⟨.IterT t _, _⟩ => create_typ t
  | _ => failwith "create_iter_prem: expected an iterated collection type"

/-- OCaml: the local `create_iter_data` of `create_iter_prem`, e.g. `("n_elem", Nat, n_lst)`. The record is built
right to left in the order of the type declaration: the collection is translated (`create_exp`) before its element
type (`elem_typ_of`). -/
def create_iter_data (ctx : Ctx) (iter_variant : Iter) (c : Iter_component_il) : GenM Iter_component_lean := do
  let coll ← create_exp ctx c.exp
  let typ ← (elem_typ_of c.exp : GenM Term)
  pure { iteration_variable := elem_name c.id,
         iteration_variable_typ := typ,
         collection_being_ranged_over := to_list_if_opt iter_variant coll }

/-- OCaml: the local `typed_binder` of `create_iter_prem`: `(n_elem : Nat)`. -/
def typed_binder (c : Iter_component_lean) : Fun_binder :=
  .BracketedBinder_FB (.ExplicitParam ⟨.Ident_IOH c.iteration_variable, []⟩ c.iteration_variable_typ)

mutual
/-- OCaml: `create_prem` (backend.ml:1160): an IL premise as a Lean term (a Prop). -/
def create_prem (ctx : Ctx) (p : Prem) : GenM Term :=
  match p with
  | ⟨.RulePr id rel_args _mixop exp, _⟩ => do
    -- `rel_args` carries the relation's own TypP/DefP quantifiers; rendered before the value arguments.
    let flattened_mixop_args : List Term ← match exp with
      | ⟨.TupE exps, _, _⟩ => exps.mapM (fun x => create_exp ctx x)
      | x => do let t ← create_exp ctx x; pure [t]
    -- `List.map create_arg rel_args @ flattened_mixop_args`
    let rel_terms ← rel_args.mapM (fun a => create_arg ctx a)
    let args := rel_terms ++ flattened_mixop_args
    match args with
    | [] => pure (.Ident id.it)
    | a :: as_ => pure (.FunApp (.Ident id.it) ⟨.Term a, as_.map Argument.Term⟩)
  | ⟨.IfPr exp, _⟩ => create_exp_as_prop ctx exp
  | ⟨.IterPr inner_prem iterexp, _⟩ => create_iter_prem ctx inner_prem iterexp
  | ⟨.NegPr inner_prem, _⟩ => do
    let t ← create_prem ctx inner_prem
    pure (.Not t)
  | ⟨.ElsePr, _⟩ => failwith "create_prem: ElsePr should have been filtered out by filter_else_prems"
  | ⟨.LetPr _ _ _, _⟩ => failwith "LetPr should have been handled separately"
termination_by sizeOf p

/-- OCaml: `create_iter_prem` (backend.ml:1214): `IterPr(p, (iter, xes))` as a `Forall`/`Forall_k` application.
Each iteration component is one iteration variable, its type and the collection it ranges over: for `ListN (n, i)`
first the index (`i`, or `_` without a name, over `List.range n`), then one per `(x, xs)` of the iterexp (`x_elem`
over `xs`, `Option.toList xs` for `Opt`); 1 component gives `Forall (fun (x_elem : T) => p) xs`, k ≥ 2 components
`Forall_k (fun … => p) xs₁ … xs_k`, 0 components the premise itself. -/
def create_iter_prem (ctx : Ctx) (prem : Prem) (iterexp : Iterexp) : GenM Term := do
  let iter_variant := iterexp.1
  let iter_items := iterexp.2
  -- Just for tidiness, package into record syntax
  let iter_components_il : List Iter_component_il := iter_items.map (fun ie => { id := ie.1, exp := ie.2 })
  -- `iter_components = Option.to_list supporting_iterations @ List.map create_iter_data iter_components_il`:
  -- `supporting_iterations` is let-bound first (it translates the `ListN` bound), then the map runs in list order.
  let supporting_iterations : Option Iter_component_lean ← match iter_variant with
    | .ListN n_exp maybe_idx => do
      let idx := match maybe_idx with
        | some idx => idx.it
        | none => "_"
      let tn ← create_exp ctx n_exp
      pure (some {
        iteration_variable := idx,
        iteration_variable_typ := .Ident "Nat",
        -- List.range k
        collection_being_ranged_over := .FunApp (.DotProj (.Ident "List") (.Ident "range")) ⟨.Term tn, []⟩ })
    | _ => pure none
  let iter_data ← iter_components_il.mapM (fun c => create_iter_data ctx iter_variant c)
  let iter_components : List Iter_component_lean := supporting_iterations.toList ++ iter_data
  -- Rename code properly with "_elem" (only the real components, never the index)
  let substs := iter_components_il.map (fun c => (c.id.it, Term.Ident (elem_name c.id)))
  let body ← do
    let t ← create_prem ctx prem
    pure (subst_lean_term substs t)
  match iter_components with
  | [] => pure body   -- Arity 0: degenerate, no iteration, emit premise directly
  | [c] => do
    -- Arity 1: Forall (fun (n_elem : Nat) => body) collection
    modify (fun u => { u with used_prem_arities := 1 :: u.used_prem_arities })
    pure (.FunApp (.Ident (forall_with_arity 1))
      ⟨.Term (.Lambda ⟨typed_binder c, []⟩ body), [.Term c.collection_being_ranged_over]⟩)
  | c0 :: cs => do
    -- Arity ≥ 2: ForallN (fun (id₁_elem : T₁) … (idN_elem : TN) => body) xs₁ … xsN
    let arity := iter_components.length
    modify (fun u => { u with used_prem_arities := arity :: u.used_prem_arities })
    let lambda : Term := .Lambda ⟨typed_binder c0, cs.map typed_binder⟩ body
    pure (.FunApp (.Ident (forall_with_arity arity))
      ⟨.Term lambda, iter_components.map (fun c => Argument.Term c.collection_being_ranged_over)⟩)
termination_by sizeOf prem + sizeOf iterexp
decreasing_by
  all_goals simp_wf
  all_goals (cases iterexp; simp; omega)
end

/-- OCaml: `filter_else_prems` (backend.ml:1431): `ElsePr` ("-- otherwise") carries no condition; drop it. -/
def filter_else_prems (prems : List Prem) : List Prem :=
  prems.filter (fun p => match p with | ⟨.ElsePr, _⟩ => false | _ => true)

/-- Is the premise a `LetPr` (no OCaml counterpart: the predicate of `separate_out_let_prems_in_order`). -/
def is_let_prem (p : Prem) : Bool :=
  match p with
  | ⟨.LetPr _ _ _, _⟩ => true
  | _ => false

/-- OCaml: `separate_out_let_prems_in_order` (backend.ml:1444): the `LetPr`s and the others, each in IL order. -/
def separate_out_let_prems_in_order (prems : List Prem) : List Prem × List Prem :=
  prems.partition is_let_prem

/-- OCaml: `append_prems_to_prop` (backend.ml:1462): for inductive proposition constructors, each premise on its
own line. -/
def append_prems_to_prop (ctx : Ctx) (conclusion : Term) (prems : List Prem) : GenM Term := do
  let prems := filter_else_prems prems
  match prems with
  | [] => pure conclusion
  | _ => do
    let ts ← prems.mapM (fun p => create_prem ctx p)
    pure (.Premises (ts ++ [conclusion]))

/-- OCaml: the local `prepend_let_prem` of `prepend_let_prems` (backend.ml:1469). Record `{pat; type_; value}`
evaluated right to left: `value` (`exp2`) first. -/
def prepend_let_prem (ctx : Ctx) (p : Prem) (next : Term) : GenM Term :=
  match p with
  | ⟨.LetPr _ exp1 exp2, _⟩ => do
    let value ← create_exp ctx exp2
    let pat ← create_exp ctx exp1
    pure (.Let [] (.LetPatDecl { pat := pat, type_ := none, value := value }) next)
  | _ => failwith "create_let_prems: expected only LetPr"

/-- OCaml: `prepend_let_prems` (backend.ml:1468): `List.fold_right prepend_let_prem prems next` (the last
premise is translated first, as `List.foldrM`). -/
def prepend_let_prems (ctx : Ctx) (prems : List Prem) (next : Term) : GenM Term :=
  prems.foldrM (fun p acc => prepend_let_prem ctx p acc) next

/-- OCaml: `append_prems_to_term` (backend.ml:1486): for definition bodies, `let`s first, then a flat
`P₁ → … → term` chain. -/
def append_prems_to_term (ctx : Ctx) (term : Term) (prems : List Prem) : GenM Term := do
  let prems := filter_else_prems prems
  if prems.isEmpty then pure term
  else do
    let (let_prems, other_prems) := separate_out_let_prems_in_order prems
    let prems_as_terms ← other_prems.mapM (fun p => create_prem ctx p)
    let chain ← (create_curried_func (prems_as_terms ++ [term]) : GenM Term)
    prepend_let_prems ctx let_prems chain

/-! ## Sanity lemmas -/

theorem forall_with_arity_one : forall_with_arity 1 = "Forall" := rfl
example : forall_with_arity 2 = "Forall₂" := by decide

theorem make_proj_one (i : Nat) (b : Term) : make_proj i 1 b = b := rfl

/-- The last component of a left-nested tuple is always `.2`. -/
theorem make_proj_last (n : Nat) (b : Term) : make_proj (n + 1) (n + 2) b = .DotProj b (.Ident "2") := by
  simp [make_proj]

/-- A non-last component recurses into the left sub-tuple. -/
theorem make_proj_step (i n : Nat) (b : Term) (h : i ≠ n + 1) :
    make_proj i (n + 2) b = make_proj i (n + 1) (.DotProj b (.Ident "1")) := by
  simp [make_proj, h]

example : make_proj 0 3 (.Ident "t") = .DotProj (.DotProj (.Ident "t") (.Ident "1")) (.Ident "1") := rfl

/-- `filter_else_prems` removes exactly the `ElsePr`s. -/
theorem filter_else_prems_mem (p : Prem) (ps : List Prem) :
    p ∈ filter_else_prems ps ↔ p ∈ ps ∧ p.it ≠ .ElsePr := by
  rcases p with ⟨it, at_⟩
  cases it <;> simp [filter_else_prems, Prem.it]

/-- `separate_out_let_prems_in_order` is an order-preserving partition. -/
theorem separate_out_let_prems_in_order_eq (ps : List Prem) :
    separate_out_let_prems_in_order ps = (ps.filter is_let_prem, ps.filter (fun p => !is_let_prem p)) := by
  simp [separate_out_let_prems_in_order, List.partition_eq_filter_filter, Function.comp_def]

/-- Without premises (after dropping `ElsePr`), a body is unchanged. -/
theorem append_prems_to_term_nil (ctx : Ctx) (t : Term) (u : Usage) :
    (append_prems_to_term ctx t []).run u = (.ok t, u) := rfl

theorem make_left_zip_two (a b : Term) :
    make_left_zip [a, b] = .ok (.FunApp (.RightPipelineField a (.Ident "zip")) ⟨.Term b, []⟩) := rfl

end SpecTec.Backend.Lean.Backend
