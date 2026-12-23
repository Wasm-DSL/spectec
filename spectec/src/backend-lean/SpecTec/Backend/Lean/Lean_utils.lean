/-
Substitution of variables in Lean terms (`subst_lean_term`), the part of OCaml `lean_utils.ml` (at commit 2de84414c, see `Backend.lean`)
that the backend uses. (The generic pre-order mapper of lean_utils.ml, `walk_term` with `mapper`/`base_mapper`, has no
other user and is not ported: see below.)

Pure and total; no OCaml exception is reachable.

Deviations
* `subst_lean_term` is written as DIRECT structural recursion (the OCaml builds a `mapper` whose `map_term` closes
  over `subst_lean_term` and lets `walk_term` do the other nodes; a function-valued mapper that calls its own caller
  is not a structural recursion): its non-binder cases are the traversal of `walk_term`. The agreement
  `walk_term (subst_mapper s) = subst_lean_term s`, with `subst_mapper` the literal transliteration of the OCaml
  mapper, is proved (`walk_subst_mapper`) in the full port (commit 5988846b5).
* `NonEmptyList.from_list_unsafe (List.map w_arg (NonEmptyList.to_list args))` (`walk_term`, `FunApp`) cannot raise
  (`map` preserves the length), so the Lean code maps head and tail separately: `⟨w_arg head, tail.map w_arg⟩`.
* The OCaml local helpers `w_arg`, `w_sif` and the `Let` branch's local `let_decl'` become the mutual functions
  `subst_arg`, `subst_struct_inst_field`, `subst_let_pat_decl` (termination: `sizeOf`).
* OCaml's `List.assoc_opt id substs` compares strings with polymorphic equality = `String` equality = `List.lookup`
  with the derived `BEq String`. `List.mem k bound` and `k <> var` likewise.
* The OCaml `match t with … | Ident _ | Hole _ | … | By _ -> t` leaf case keeps the original node (`By` tactics are
  NOT visited, binder types of `Lambda` are NOT visited, the field of `DotProj` and the 2nd term of
  `RightPipelineField` are not variables): all reproduced.
-/
import SpecTec.Backend.Lean.Util
import SpecTec.Backend.Lean.Lean_ast

namespace SpecTec.Backend.Lean.Lean_utils
open SpecTec.Util.Lib SpecTec.Backend.Lean.Lean_ast

/-! ## `subst_lean_term` -/

/-- `idents_of_bracketed_binder` (local helper of the `Lambda` case of `subst_lean_term`). -/
def idents_of_bracketed_binder : Bracketed_binder → List _Ident_or_hole
  | .ExplicitParam idents _ => NonEmptyList.to_list idents
  | .ImplicitParam idents _ => NonEmptyList.to_list idents
  | .InstanceParam _ => []   -- anonymous instance binder, no name to shadow with

/-- `names_of_fun_binder` (local helper of the `Lambda` case of `subst_lean_term`). -/
def names_of_fun_binder : Fun_binder → List String
  | .Ident_FB n => [n]
  | .Hole_FB => []
  | .BracketedBinder_FB bb =>
      (idents_of_bracketed_binder bb).filterMap (fun
        | .Ident_IOH n => some n)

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
    -- default structural recursion for all other nodes (= OCaml's `walk_term`):
    -- Leaves: no sub-terms to walk
    | .Hole _ | .Type_ | .Prop_
    | .Num _ | .Text _ | .AnonymousApp | .By _ => t
    -- Structural nodes
    | .FunType a b => .FunType (subst_lean_term substs a) (subst_lean_term substs b)
    | .ProdType a b => .ProdType (subst_lean_term substs a) (subst_lean_term substs b)
    | .FunApp f args =>
        .FunApp (subst_lean_term substs f) (subst_args substs args)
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
    | .UpdateStruct struct_to_update fields_to_update =>
        .UpdateStruct (subst_lean_term substs struct_to_update) (fields_to_update.map (fun f => subst_struct_inst_field substs f))
    | .IfThenElse cond then_branch else_branch =>
        .IfThenElse (subst_lean_term substs cond) (subst_lean_term substs then_branch) (subst_lean_term substs else_branch)
    | .Match match_terms cases =>
        .Match (match_terms.map (fun t => subst_lean_term substs t)) (cases.map (fun c => subst_case substs c))
    | .RightPipelineField t1 t2 => .RightPipelineField (subst_lean_term substs t1) t2   -- t2 is a method/field name
    | .Not t1 => .Not (subst_lean_term substs t1)
    | .Premises lines => .Premises (lines.map (fun t => subst_lean_term substs t))
    | .Let let_decl body =>
        .Let (match let_decl with | .LetPatDecl d => .LetPatDecl (subst_let_pat_decl substs d)) (subst_lean_term substs body)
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
  | .AssignedField l_val is_private term => .AssignedField l_val is_private (subst_lean_term substs term)
termination_by sizeOf f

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

end SpecTec.Backend.Lean.Lean_utils
