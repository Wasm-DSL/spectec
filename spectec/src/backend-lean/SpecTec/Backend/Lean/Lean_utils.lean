/-
Port of `spectec/src/backend-lean/lean_utils.ml` (generic pre-order mapper over the Lean AST and `subst_lean_term`).

Pure and total; no OCaml exception is reachable.

Deviations
* `NonEmptyList.from_list_unsafe (List.map w_arg (NonEmptyList.to_list args))` (walk_term, `FunApp`) cannot raise
  (`map` preserves the length), so the Lean code maps head and tail separately: `⟨w_arg head, tail.map w_arg⟩`.
* The OCaml local helpers `w_arg`, `w_sif`, `w_bounds` and the `Let` branch's local `let_decl'` become the mutual
  functions `walk_arg`, `walk_struct_inst_field`, `walk_slice_bounds`, `walk_let_pat_decl` (termination: `sizeOf`).
* `subst_lean_term` is written as DIRECT structural recursion (the OCaml builds a `mapper` whose
  `map_term` closes over `subst_lean_term`; a function-valued mapper that calls its own caller is not a structural
  recursion). Its non-binder cases duplicate the traversal of `walk_term`; `walk_term`/`subst_lean_term` agreement is
  the property that justifies this: PROVED as `walk_subst_mapper` (`walk_term (subst_mapper s) = subst_lean_term s`, with
  `subst_mapper` the literal transliteration of the OCaml mapper).
* OCaml's `List.assoc_opt id substs` compares strings with polymorphic equality = `String` equality = `List.lookup`
  with the derived `BEq String`. `List.mem k bound` and `k <> var` likewise.
* The OCaml `match t with … | Ident _ | Hole _ | … | By _ -> t` leaf case keeps the original node (`By` tactics are
  NOT visited, binder types of `Lambda` are NOT visited, the field of `DotProj` and the 2nd term of
  `RightPipelineField` are not variables): all reproduced.
-/
import SpecTec.Util.Lib
import SpecTec.Util.Wf
import SpecTec.Backend.Lean.Lean_ast

namespace SpecTec.Backend.Lean.Lean_utils
open SpecTec.Util.Lib SpecTec.Backend.Lean.Lean_ast

/-- OCaml `type mapper = {map_term : term -> term option}`: `none` = default structural recursion,
`some t'` = use `t'` and stop. -/
structure Mapper where
  map_term : Term → Option Term

/-- OCaml `base_mapper = { map_term = Fun.const None }`. -/
def base_mapper : Mapper := { map_term := fun _ => none }

mutual
/-- OCaml `walk_term`: generic PRE-order mapper. -/
def walk_term (m : Mapper) (t : Term) : Term :=
  match m.map_term t with
  | some t' => t'
  | none =>
    match t with
    -- Leaves: no sub-terms to walk
    | .Ident _ | .Hole _ | .Sort_ _ | .Type_ _ | .Prop_
    | .Num _ | .Text _ | .AnonymousApp | .By _ => t
    -- Structural nodes
    | .FunType a b => .FunType (walk_term m a) (walk_term m b)
    | .ProdType a b => .ProdType (walk_term m a) (walk_term m b)
    | .FunApp f args =>
        .FunApp (walk_term m f) (walk_args m args)
    | .FunAppEllipsis f args =>
        .FunAppEllipsis (walk_term m f) (args.map (fun a => walk_arg m a))
    | .BinaryInfixFunApp a1 op a2 =>
        .BinaryInfixFunApp (walk_arg m a1) (walk_term m op) (walk_arg m a2)
    | .Tuple ts => .Tuple (ts.map (fun t => walk_term m t))
    | .List ts => .List (ts.map (fun t => walk_term m t))
    | .DotProj t1 field => .DotProj (walk_term m t1) field   -- field is a selector, not a variable
    | .LeadingDot t1 => .LeadingDot (walk_term m t1)
    | .Struct fields type_annotation =>
        .Struct (fields.map (fun f => walk_struct_inst_field m f))
          (match type_annotation with | none => none | some a => some (walk_term m a))
    | .Index collection index index_type =>
        .Index (walk_term m collection) (walk_term m index) index_type
    | .Slice collection bounds => .Slice (walk_term m collection) (walk_slice_bounds m bounds)
    | .UpdateStruct struct_to_update fields_to_update =>
        .UpdateStruct (walk_term m struct_to_update) (fields_to_update.map (fun f => walk_struct_inst_field m f))
    | .Lambda params body =>
        -- Default walk does NOT filter params for capture-avoidance; that is the caller's responsibility.
        .Lambda params (walk_term m body)
    | .IfThenElse cond then_branch else_branch =>
        .IfThenElse (walk_term m cond) (walk_term m then_branch) (walk_term m else_branch)
    | .Match match_terms cases =>
        .Match (match_terms.map (fun t => walk_term m t)) (cases.map (fun c => walk_case m c))
    | .BoundedForall var collection body =>
        .BoundedForall var (walk_term m collection) (walk_term m body)
    | .RightPipelineField t1 t2 => .RightPipelineField (walk_term m t1) t2   -- t2 is a method/field name
    | .Not t1 => .Not (walk_term m t1)
    | .Premises lines => .Premises (lines.map (fun t => walk_term m t))
    | .Let let_config let_decl body =>
        .Let let_config (match let_decl with | .LetPatDecl d => .LetPatDecl (walk_let_pat_decl m d)) (walk_term m body)
    | .Sorry => .Sorry
termination_by sizeOf t

/-- OCaml `w_arg = fun (Term inner) -> Term (w inner)`. -/
def walk_arg (m : Mapper) (a : Argument) : Argument :=
  match a with
  | .Term inner => .Term (walk_term m inner)
termination_by sizeOf a

/-- `NonEmptyList.from_list_unsafe (List.map w_arg (NonEmptyList.to_list args))`, which cannot raise. -/
def walk_args (m : Mapper) (args : NonEmptyList.T Argument) : NonEmptyList.T Argument :=
  ⟨walk_arg m args.head, args.tail.map (fun a => walk_arg m a)⟩
termination_by sizeOf args
decreasing_by
  all_goals first
    | (cases args; simp_wf; omega)
    | (obtain ⟨h, t⟩ := args; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

/-- OCaml `w_sif`. -/
def walk_struct_inst_field (m : Mapper) (f : Struct_inst_field) : Struct_inst_field :=
  match f with
  | .Ident_SIF _ => f                       -- field name: not a variable
  | .AssignedField l_val is_private term => .AssignedField l_val is_private (walk_term m term)
termination_by sizeOf f

/-- OCaml `w_bounds`. -/
def walk_slice_bounds (m : Mapper) (b : _Slice_bounds) : _Slice_bounds :=
  match b with
  | .SliceFrom e => .SliceFrom (walk_term m e)
  | .SliceTo e => .SliceTo (walk_term m e)
  | .SliceBetween e1 e2 => .SliceBetween (walk_term m e1) (walk_term m e2)
termination_by sizeOf b

/-- The `Match` case lambda `fun (pats, body) -> (List.map w pats, w body)`.
Pattern binders in cases are not tracked (see `subst_lean_term`). -/
def walk_case (m : Mapper) (c : List Term × Term) : List Term × Term :=
  (c.1.map (fun p => walk_term m p), walk_term m c.2)
termination_by sizeOf c
decreasing_by
  all_goals first
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt c; omega)
    | (have := SpecTec.Util.Wf.sizeOf_fst_lt c; have := List.sizeOf_lt_of_mem ‹_ ∈ c.1›; omega)

/-- The `Let` branch: `LetPatDecl { pat = w d.pat; type_ = Option.map w d.type_; value = w d.value }`. -/
def walk_let_pat_decl (m : Mapper) (d : Let_pat_decl) : Let_pat_decl :=
  match d with
  | ⟨pat, type_, value⟩ =>
    ⟨walk_term m pat, (match type_ with | none => none | some a => some (walk_term m a)), walk_term m value⟩
termination_by sizeOf d
end

/-! ## `subst_lean_term` -/

/-- `idents_of_bracketed_binder` (local helper of the `Lambda` case of `subst_lean_term`). -/
def idents_of_bracketed_binder : Bracketed_binder → List _Ident_or_hole
  | .ExplicitParam idents _ => NonEmptyList.to_list idents
  | .ImplicitParam idents _ => NonEmptyList.to_list idents
  | .OptAutoParam idents _ _ => NonEmptyList.to_list idents
  | .InstanceParam _ => []   -- anonymous instance binder, no name to shadow with

/-- `names_of_fun_binder` (local helper of the `Lambda` case of `subst_lean_term`). -/
def names_of_fun_binder : Fun_binder → List String
  | .Ident_FB n => [n]
  | .Hole_FB => []
  | .BracketedBinder_FB bb =>
      (idents_of_bracketed_binder bb).filterMap (fun
        | .Ident_IOH n => some n
        | .Hole_IOH _ => none)

mutual
/-- OCaml `subst_lean_term substs t`: replace every free `Ident` occurrence according to `substs` (first match wins),
stopping at the binders `Lambda` / `BoundedForall` that rebind a key. NOT capture-avoiding for the free variables of the
replacements, substitutes in `Match`/`Let` patterns and in type positions: bug-compatible. -/
def subst_lean_term (substs : List (String × Term)) (t : Term) : Term :=
    match t with
    | .Ident id =>
        (match substs.lookup id with
         | some repl => repl
         | none => .Ident id)
    | .Lambda params body =>
        -- CAPTURE-AVOIDANCE: remove any substs whose key is rebound by a param.
        let bound := (NonEmptyList.to_list params).flatMap names_of_fun_binder
        let inner_substs := substs.filter (fun kv => !(bound.contains kv.1))
        .Lambda params (subst_lean_term inner_substs body)
    | .BoundedForall var collection body =>
        -- CAPTURE-AVOIDANCE: remove `var` from substs before entering body; `collection` is not under the binder.
        let inner_substs := substs.filter (fun kv => !(kv.1 == var))
        .BoundedForall var (subst_lean_term substs collection) (subst_lean_term inner_substs body)
    -- default structural recursion for all other nodes (= `walk_term`):
    -- Leaves: no sub-terms to walk
    | .Hole _ | .Sort_ _ | .Type_ _ | .Prop_
    | .Num _ | .Text _ | .AnonymousApp | .By _ => t
    -- Structural nodes
    | .FunType a b => .FunType (subst_lean_term substs a) (subst_lean_term substs b)
    | .ProdType a b => .ProdType (subst_lean_term substs a) (subst_lean_term substs b)
    | .FunApp f args =>
        .FunApp (subst_lean_term substs f) (subst_args substs args)
    | .FunAppEllipsis f args =>
        .FunAppEllipsis (subst_lean_term substs f) (args.map (fun a => subst_arg substs a))
    | .BinaryInfixFunApp a1 op a2 =>
        .BinaryInfixFunApp (subst_arg substs a1) (subst_lean_term substs op) (subst_arg substs a2)
    | .Tuple ts => .Tuple (ts.map (fun t => subst_lean_term substs t))
    | .List ts => .List (ts.map (fun t => subst_lean_term substs t))
    | .DotProj t1 field => .DotProj (subst_lean_term substs t1) field   -- field is a selector, not a variable
    | .LeadingDot t1 => .LeadingDot (subst_lean_term substs t1)
    | .Struct fields type_annotation =>
        .Struct (fields.map (fun f => subst_struct_inst_field substs f))
          (match type_annotation with | none => none | some a => some (subst_lean_term substs a))
    | .Index collection index index_type =>
        .Index (subst_lean_term substs collection) (subst_lean_term substs index) index_type
    | .Slice collection bounds => .Slice (subst_lean_term substs collection) (subst_slice_bounds substs bounds)
    | .UpdateStruct struct_to_update fields_to_update =>
        .UpdateStruct (subst_lean_term substs struct_to_update) (fields_to_update.map (fun f => subst_struct_inst_field substs f))
    | .IfThenElse cond then_branch else_branch =>
        .IfThenElse (subst_lean_term substs cond) (subst_lean_term substs then_branch) (subst_lean_term substs else_branch)
    | .Match match_terms cases =>
        .Match (match_terms.map (fun t => subst_lean_term substs t)) (cases.map (fun c => subst_case substs c))
    | .RightPipelineField t1 t2 => .RightPipelineField (subst_lean_term substs t1) t2   -- t2 is a method/field name
    | .Not t1 => .Not (subst_lean_term substs t1)
    | .Premises lines => .Premises (lines.map (fun t => subst_lean_term substs t))
    | .Let let_config let_decl body =>
        .Let let_config (match let_decl with | .LetPatDecl d => .LetPatDecl (subst_let_pat_decl substs d)) (subst_lean_term substs body)
    | .Sorry => .Sorry
termination_by sizeOf t

/-- OCaml `w_arg = fun (Term inner) -> Term (w inner)`. -/
def subst_arg (substs : List (String × Term)) (a : Argument) : Argument :=
  match a with
  | .Term inner => .Term (subst_lean_term substs inner)
termination_by sizeOf a

/-- `NonEmptyList.from_list_unsafe (List.map w_arg (NonEmptyList.to_list args))`, which cannot raise. -/
def subst_args (substs : List (String × Term)) (args : NonEmptyList.T Argument) : NonEmptyList.T Argument :=
  ⟨subst_arg substs args.head, args.tail.map (fun a => subst_arg substs a)⟩
termination_by sizeOf args
decreasing_by
  all_goals first
    | (cases args; simp_wf; omega)
    | (obtain ⟨h, t⟩ := args; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

/-- OCaml `w_sif`. -/
def subst_struct_inst_field (substs : List (String × Term)) (f : Struct_inst_field) : Struct_inst_field :=
  match f with
  | .Ident_SIF _ => f                       -- field name: not a variable
  | .AssignedField l_val is_private term => .AssignedField l_val is_private (subst_lean_term substs term)
termination_by sizeOf f

/-- OCaml `w_bounds`. -/
def subst_slice_bounds (substs : List (String × Term)) (b : _Slice_bounds) : _Slice_bounds :=
  match b with
  | .SliceFrom e => .SliceFrom (subst_lean_term substs e)
  | .SliceTo e => .SliceTo (subst_lean_term substs e)
  | .SliceBetween e1 e2 => .SliceBetween (subst_lean_term substs e1) (subst_lean_term substs e2)
termination_by sizeOf b

/-- The `Match` case lambda `fun (pats, body) -> (List.map w pats, w body)`.
Pattern binders in cases are not tracked (see `subst_lean_term`). -/
def subst_case (substs : List (String × Term)) (c : List Term × Term) : List Term × Term :=
  (c.1.map (fun p => subst_lean_term substs p), subst_lean_term substs c.2)
termination_by sizeOf c
decreasing_by
  all_goals first
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt c; omega)
    | (have := SpecTec.Util.Wf.sizeOf_fst_lt c; have := List.sizeOf_lt_of_mem ‹_ ∈ c.1›; omega)

/-- The `Let` branch: `LetPatDecl { pat = w d.pat; type_ = Option.map w d.type_; value = w d.value }`. -/
def subst_let_pat_decl (substs : List (String × Term)) (d : Let_pat_decl) : Let_pat_decl :=
  match d with
  | ⟨pat, type_, value⟩ =>
    ⟨subst_lean_term substs pat, (match type_ with | none => none | some a => some (subst_lean_term substs a)), subst_lean_term substs value⟩
termination_by sizeOf d
end

/-! ## Sanity lemmas (no OCaml counterpart) -/

theorem map_eq_self_of_mem {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  rw [List.map_congr_left h]; exact List.map_id' l

theorem base_mapper_map_term (t : Term) : base_mapper.map_term t = none := rfl

/-- `walk_term base_mapper` is the identity. -/
theorem walk_term_base_mapper (t : Term) : walk_term base_mapper t = t := by
  have key := walk_term.mutual_induct base_mapper
    (fun t => walk_term base_mapper t = t)
    (fun d => walk_let_pat_decl base_mapper d = d)
    (fun c => walk_case base_mapper c = c)
    (fun b => walk_slice_bounds base_mapper b = b)
    (fun f => walk_struct_inst_field base_mapper f = f)
    (fun a => walk_arg base_mapper a = a)
    (fun a => walk_args base_mapper a = a)
  suffices main : (∀ t, walk_term base_mapper t = t) ∧ (∀ d, walk_let_pat_decl base_mapper d = d) ∧
      (∀ c, walk_case base_mapper c = c) ∧ (∀ b, walk_slice_bounds base_mapper b = b) ∧
      (∀ f, walk_struct_inst_field base_mapper f = f) ∧ (∀ a, walk_arg base_mapper a = a) ∧
      (∀ a, walk_args base_mapper a = a) from main.1 t
  apply key
  all_goals clear key
  all_goals intros
  all_goals (try simp only [walk_term, base_mapper_map_term])
  all_goals first
    | (have h := ‹base_mapper.map_term _ = some _›; rw [base_mapper_map_term] at h; cases h)
    | (apply map_eq_self_of_mem; assumption)
    | (simp [*, walk_arg, walk_struct_inst_field, walk_slice_bounds]; done)
    | (simp [*]; apply map_eq_self_of_mem; assumption)
    | skip
  case case20 =>
    rename_i fs ta _ ih2 ih1
    rw [walk_term.eq_def]; simp only [base_mapper_map_term]
    rw [map_eq_self_of_mem ih2]
    cases ta with
    | none => rfl
    | some a =>
      simp only at ih1
      simp only [ih1]
  case case26 =>
    rename_i ms cs _ ih2 ih1
    rw [map_eq_self_of_mem ih2, map_eq_self_of_mem ih1]
  case case31 =>
    rename_i lc ld b _ ih2 ih1
    rw [walk_term.eq_def]; simp only [base_mapper_map_term]
    rw [ih1]
    cases ld with
    | LetPatDecl d =>
      simp only at ih2
      simp only [ih2]
  case case33 =>
    rename_i p ty v ih3 ih2 ih1
    rw [walk_let_pat_decl.eq_def]
    dsimp only
    rw [ih3, ih1]
    cases ty with
    | none => rfl
    | some a =>
      simp only at ih2
      simp only [ih2]
  case case34 =>
    rename_i c ih2 ih1
    simp only [walk_case]
    rw [map_eq_self_of_mem ih2, ih1]
  case case41 =>
    rename_i args ih2 ih1
    simp only [walk_args]
    rw [ih2, map_eq_self_of_mem ih1]
  done

/-- The empty substitution is the identity. -/
theorem subst_lean_term_nil (t : Term) : subst_lean_term [] t = t := by
  have key := subst_lean_term.mutual_induct
    (fun s t => s = [] → subst_lean_term s t = t)
    (fun s d => s = [] → subst_let_pat_decl s d = d)
    (fun s c => s = [] → subst_case s c = c)
    (fun s b => s = [] → subst_slice_bounds s b = b)
    (fun s f => s = [] → subst_struct_inst_field s f = f)
    (fun s a => s = [] → subst_arg s a = a)
    (fun s a => s = [] → subst_args s a = a)
  suffices main : (∀ s t, s = [] → subst_lean_term s t = t) ∧ (∀ s d, s = [] → subst_let_pat_decl s d = d) ∧
      (∀ s c, s = [] → subst_case s c = c) ∧ (∀ s b, s = [] → subst_slice_bounds s b = b) ∧
      (∀ s f, s = [] → subst_struct_inst_field s f = f) ∧ (∀ s a, s = [] → subst_arg s a = a) ∧
      (∀ s a, s = [] → subst_args s a = a) from main.1 [] t rfl
  apply key
  all_goals clear key
  all_goals intros
  all_goals (try subst_vars)
  all_goals (try simp only [subst_lean_term])
  all_goals (try simp +zetaDelta only [forall_const, List.attach_nil, List.filter_nil, List.unattach_nil, List.lookup] at *)
  all_goals first
    | (apply map_eq_self_of_mem; assumption)
    | (simp [*, subst_arg, subst_struct_inst_field, subst_slice_bounds]; done)
    | (simp [*]; apply map_eq_self_of_mem; assumption)
    | skip
  case case22 =>
    rename_i fs ta ih2 ih1
    rw [subst_lean_term.eq_def]
    dsimp only
    rw [map_eq_self_of_mem ih2]
    cases ta with
    | none => rfl
    | some a =>
      simp only at ih1
      simp only [ih1]
  case case27 =>
    rename_i ms cs ih2 ih1
    rw [map_eq_self_of_mem ih2, map_eq_self_of_mem ih1]
  case case31 =>
    rename_i lc ld b ih2 ih1
    rw [subst_lean_term.eq_def]
    dsimp only
    rw [ih1]
    cases ld with
    | LetPatDecl d =>
      simp only at ih2
      simp only [ih2]
  case case33 =>
    rename_i p ty v ih3 ih2 ih1
    rw [subst_let_pat_decl.eq_def]
    dsimp only
    rw [ih3, ih1]
    cases ty with
    | none => rfl
    | some a =>
      simp only at ih2
      simp only [ih2]
  case case34 =>
    rename_i c ih2 ih1
    simp only [subst_case]
    rw [map_eq_self_of_mem ih2, ih1]
  case case41 =>
    rename_i args ih2 ih1
    simp only [subst_args]
    rw [ih2, map_eq_self_of_mem ih1]
  done

/-- The `Ident` case of `subst_lean_term` (first match wins; unknown names stay). -/
theorem subst_lean_term_ident (s : List (String × Term)) (x : String) :
    subst_lean_term s (.Ident x) = (s.lookup x).getD (.Ident x) := by
  rw [subst_lean_term.eq_def]
  dsimp only
  cases s.lookup x <;> rfl

/-- Substituting under a binder-free leaf changes nothing. -/
theorem subst_lean_term_prop (s : List (String × Term)) : subst_lean_term s .Prop_ = .Prop_ := by
  rw [subst_lean_term.eq_def]

/-- A `BoundedForall` substitutes in its `collection` with the full substitution. -/
theorem subst_lean_term_boundedForall (s : List (String × Term)) (var : Ident) (c b : Term) :
    subst_lean_term s (.BoundedForall var c b) =
      .BoundedForall var (subst_lean_term s c) (subst_lean_term (s.filter (fun kv => !(kv.1 == var))) b) := by
  rw [subst_lean_term.eq_def]

/-- The `mapper` that the OCaml `subst_lean_term` hands to `walk_term`, transliterated literally (its binder cases call
`subst_lean_term` itself; here that is the direct structural function above). -/
def subst_mapper (substs : List (String × Term)) : Mapper where
  map_term
    | .Ident id =>
        some (match substs.lookup id with
              | some repl => repl
              | none => .Ident id)
    | .Lambda params body =>
        let bound := (NonEmptyList.to_list params).flatMap names_of_fun_binder
        let inner_substs := substs.filter (fun kv => !(bound.contains kv.1))
        some (.Lambda params (subst_lean_term inner_substs body))
    | .BoundedForall var collection body =>
        let inner_substs := substs.filter (fun kv => !(kv.1 == var))
        some (.BoundedForall var (subst_lean_term substs collection) (subst_lean_term inner_substs body))
    | _ => none

private theorem sm_Hole (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Hole x0) = none := by intros; rfl
private theorem sm_FunType (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.FunType x0 x1) = none := by intros; rfl
private theorem sm_Sort_ (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Sort_ x0) = none := by intros; rfl
private theorem sm_Type_ (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Type_ x0) = none := by intros; rfl
private theorem sm_Prop_ (s : List (String × Term)) : (subst_mapper s).map_term (.Prop_) = none := rfl
private theorem sm_ProdType (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.ProdType x0 x1) = none := by intros; rfl
private theorem sm_FunApp (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.FunApp x0 x1) = none := by intros; rfl
private theorem sm_FunAppEllipsis (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.FunAppEllipsis x0 x1) = none := by intros; rfl
private theorem sm_Num (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Num x0) = none := by intros; rfl
private theorem sm_Text (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Text x0) = none := by intros; rfl
private theorem sm_BinaryInfixFunApp (s : List (String × Term)) : ∀ x0 x1 x2, (subst_mapper s).map_term (.BinaryInfixFunApp x0 x1 x2) = none := by intros; rfl
private theorem sm_Tuple (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Tuple x0) = none := by intros; rfl
private theorem sm_DotProj (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.DotProj x0 x1) = none := by intros; rfl
private theorem sm_LeadingDot (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.LeadingDot x0) = none := by intros; rfl
private theorem sm_Struct (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.Struct x0 x1) = none := by intros; rfl
private theorem sm_List (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.List x0) = none := by intros; rfl
private theorem sm_Index (s : List (String × Term)) : ∀ x0 x1 x2, (subst_mapper s).map_term (.Index x0 x1 x2) = none := by intros; rfl
private theorem sm_Slice (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.Slice x0 x1) = none := by intros; rfl
private theorem sm_UpdateStruct (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.UpdateStruct x0 x1) = none := by intros; rfl
private theorem sm_IfThenElse (s : List (String × Term)) : ∀ x0 x1 x2, (subst_mapper s).map_term (.IfThenElse x0 x1 x2) = none := by intros; rfl
private theorem sm_Match (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.Match x0 x1) = none := by intros; rfl
private theorem sm_By (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.By x0) = none := by intros; rfl
private theorem sm_RightPipelineField (s : List (String × Term)) : ∀ x0 x1, (subst_mapper s).map_term (.RightPipelineField x0 x1) = none := by intros; rfl
private theorem sm_AnonymousApp (s : List (String × Term)) : (subst_mapper s).map_term (.AnonymousApp) = none := rfl
private theorem sm_Not (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Not x0) = none := by intros; rfl
private theorem sm_Sorry (s : List (String × Term)) : (subst_mapper s).map_term (.Sorry) = none := rfl
private theorem sm_Premises (s : List (String × Term)) : ∀ x0, (subst_mapper s).map_term (.Premises x0) = none := by intros; rfl
private theorem sm_Let (s : List (String × Term)) : ∀ x0 x1 x2, (subst_mapper s).map_term (.Let x0 x1 x2) = none := by intros; rfl

/-- FAITHFULNESS of the direct structural `subst_lean_term`: it equals `walk_term` run with the OCaml mapper. This is
the property that justifies the duplicated traversal (header, "Deviations"): `walk_term (subst_mapper s) = subst_lean_term s`. -/
theorem walk_subst_mapper (s : List (String × Term)) (t : Term) :
    walk_term (subst_mapper s) t = subst_lean_term s t := by
  have key := subst_lean_term.mutual_induct
    (fun s t => walk_term (subst_mapper s) t = subst_lean_term s t)
    (fun s d => walk_let_pat_decl (subst_mapper s) d = subst_let_pat_decl s d)
    (fun s c => walk_case (subst_mapper s) c = subst_case s c)
    (fun s b => walk_slice_bounds (subst_mapper s) b = subst_slice_bounds s b)
    (fun s f => walk_struct_inst_field (subst_mapper s) f = subst_struct_inst_field s f)
    (fun s a => walk_arg (subst_mapper s) a = subst_arg s a)
    (fun s a => walk_args (subst_mapper s) a = subst_args s a)
  suffices main : (∀ s t, walk_term (subst_mapper s) t = subst_lean_term s t) ∧
      (∀ s d, walk_let_pat_decl (subst_mapper s) d = subst_let_pat_decl s d) ∧
      (∀ s c, walk_case (subst_mapper s) c = subst_case s c) ∧
      (∀ s b, walk_slice_bounds (subst_mapper s) b = subst_slice_bounds s b) ∧
      (∀ s f, walk_struct_inst_field (subst_mapper s) f = subst_struct_inst_field s f) ∧
      (∀ s a, walk_arg (subst_mapper s) a = subst_arg s a) ∧
      (∀ s a, walk_args (subst_mapper s) a = subst_args s a) from main.1 s t
  apply key
  all_goals clear key
  all_goals intros
  all_goals (try simp only [walk_term, subst_lean_term, sm_Hole, sm_FunType, sm_Sort_, sm_Type_, sm_Prop_, sm_ProdType, sm_FunApp, sm_FunAppEllipsis, sm_Num, sm_Text, sm_BinaryInfixFunApp, sm_Tuple, sm_DotProj, sm_LeadingDot, sm_List, sm_Index, sm_Slice, sm_UpdateStruct, sm_IfThenElse, sm_Match, sm_By, sm_RightPipelineField, sm_AnonymousApp, sm_Not, sm_Sorry, sm_Premises])
  all_goals first
    | (simp only [subst_mapper]; done)
    | (apply map_eq_self_of_mem; assumption)
    | (simp [*, walk_arg, subst_arg, walk_struct_inst_field, subst_struct_inst_field, walk_slice_bounds, subst_slice_bounds]; done)
    | (simp [*]; apply map_eq_self_of_mem; assumption)
    | skip
  case case16 =>
    rename_i f args ih2 ih1
    rw [ih2, List.map_congr_left ih1]
  case case18 =>
    rename_i ts ih1
    rw [List.map_congr_left ih1]
  case case19 =>
    rename_i ts ih1
    rw [List.map_congr_left ih1]
  case case30 =>
    rename_i ts ih1
    rw [List.map_congr_left ih1]
  case case25 =>
    rename_i s fs ih2 ih1
    rw [ih2, List.map_congr_left ih1]
  case case22 =>
    rename_i fs ta ih2 ih1
    rw [walk_term.eq_def, subst_lean_term.eq_def]
    simp only [sm_Struct]
    rw [List.map_congr_left ih2]
    cases ta with
    | none => rfl
    | some a =>
      simp only at ih1
      simp only [ih1]
  case case27 =>
    rename_i ms cs ih2 ih1
    rw [List.map_congr_left ih2, List.map_congr_left ih1]
  case case31 =>
    rename_i lc ld b ih2 ih1
    rw [walk_term.eq_def, subst_lean_term.eq_def]
    simp only [sm_Let]
    rw [ih1]
    cases ld with
    | LetPatDecl d =>
      simp only at ih2
      simp only [ih2]
  case case33 =>
    rename_i p ty v ih3 ih2 ih1
    rw [walk_let_pat_decl.eq_def, subst_let_pat_decl.eq_def]
    dsimp only
    rw [ih3, ih1]
    cases ty with
    | none => rfl
    | some a =>
      simp only at ih2
      simp only [ih2]
  case case34 =>
    rename_i c ih2 ih1
    simp only [walk_case, subst_case]
    rw [List.map_congr_left ih2, ih1]
  case case41 =>
    rename_i args ih2 ih1
    simp only [walk_args, subst_args]
    rw [ih2, List.map_congr_left ih1]
  done

end SpecTec.Backend.Lean.Lean_utils
