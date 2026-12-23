/-
Port of `spectec/src/backend-lean/backend.ml`, part 4 of 4: from `create_def_construct` to `create_script` (function
definitions with match compilation, opaque definitions, mutual groups, the dispatcher `create_def`, the prologue and
`create_script`). Parts 1-3: `Backend/Exp.lean`, `Backend/Prem.lean`, `Backend/Types.lean` (all re-exported by
importing this file).

Effects
* `create_def` & co. run in `DefM = ResultS St`, `St = {usage : Usage, warnings : List Warning}`: they record usage
  (`GenM` code is run through `liftGen`) and collect the warnings of `remove_overlapping_clauses` (which the OCaml
  prints on stderr at once). Everything is total: the backend no longer evaluates IL expressions.
* `create_script` is pure: it starts from a fresh `Usage` (the resets of the usage refs at the start of the OCaml `create_script`) and returns the
  script or the OCaml exception, together with the warnings printed before it, in order (the exception layer is
  above the state, so the warnings survive an exception, as on the OCaml's stderr). The OCaml global `analysis` is
  set at the start of `create_script`: here it forms the `Ctx`. `print_cfg` is the `--print-il-notes` setting (it
  only reaches failure messages).

Deviations (no behavioural difference)
* `create_def_construct`'s local functions (`is_deconstruction`, `clause_deconstruction_list`, `create_clause`,
  `arg_to_lhs_pattern`, `rename_il_vars`, `create_match_term`) are top-level functions with the same names; the
  three copies of the `TypP`/`ExpP`/`DefP` signature builder of `create_def_construct` and the builtin arm of
  `create_opaque_construct` (identical, message "…here 2, got: …") are `params_as_binders`.
* `create_clause`: `List.mem arg args_deconstructed_in_other_clauses_but_not_here` (OCaml polymorphic equality on
  `Il.Ast.arg`) is `is_passthrough_arg arg` = "not a deconstruction": the argument comes from the same
  clause, a pass-through argument (VarE/VarT/DefA) is a member of that list (itself; OCaml's `List.mem` uses
  `compare`, which is reflexive), a deconstructed one cannot be structurally equal to any pass-through one (different
  constructors). `is_deconstruction` has already succeeded on every argument at that point.
* `create_mutual_construct` calls `create_def` twice per member, as the OCaml (results and recorded usage identical;
  the warnings of a member are collected twice, as the OCaml prints them twice). That double warning needs a mutual
  group of two or more definitions/abbreviations with a function among them, which looks unreachable from a source
  spec: DefToRel turns the functions of a mutual group of functions into relations or moves them out of the group,
  and no source with an abbreviation and a function in one group was found. Only a hand-made IL JSON reaches it.
-/
import SpecTec.Backend.Lean.Backend.Types
import SpecTec.Il.Walk
import SpecTec.Util.OCaml

namespace SpecTec.Backend.Lean.Backend
open SpecTec.Util.Source SpecTec.Util.Monad SpecTec.Util.Lib SpecTec.Util.OCaml
open SpecTec.Util.Error (Exn Result failwith)
open SpecTec.Il.Ast
open SpecTec.Backend.Lean.Lean_ast SpecTec.Backend.Lean.Lean_builder SpecTec.Backend.Lean.Lean_utils
open SpecTec.Backend.Lean.Whole_file_analyses

/-! ## State and lifts (no OCaml counterpart) -/

/-- The state of definition generation: the usage record and the warnings so far (in the order of the OCaml prints). -/
structure St where
  usage : Usage
  warnings : List Warning

/-- The monad of `create_def` & co. -/
abbrev DefM := ResultS St

/-- Run a `GenM` computation on the usage component. -/
def liftGen {α : Type} (x : GenM α) : DefM α :=
  ResultS.zoom St.usage (fun u s => { s with usage := u }) x

/-! ## Function definitions -/

/-- The signature builder of `create_def_construct` / the builtin arm of `create_opaque_construct`
(backend.ml:2403-2451, 2890-2938): each TypP emits `(X : Type)`, then `[BEq X]` / `[Inhabited X]` as needed; ExpP
and DefP one binder each. -/
def params_as_binders (ctx : Ctx) (typp_names_needing_beq typp_names_needing_inhabited : List String)
    (params : List Param) : Result (List _Params) := do
  let bss ← params.mapM (fun p => match p with
    | ⟨.TypP t, _⟩ =>
      let explicit : _Params := .BracketedBinder (.ExplicitParam ⟨.Ident_IOH t.it, []⟩ (.Type_ none))
      let beq : List _Params :=
        if typp_names_needing_beq.contains t.it then
          [.BracketedBinder (.InstanceParam (.FunApp (.Ident "BEq") ⟨.Term (.Ident t.it), []⟩))]
        else []
      let inhabited : List _Params :=
        if typp_names_needing_inhabited.contains t.it then
          [.BracketedBinder (.InstanceParam (.FunApp (.Ident "Inhabited") ⟨.Term (.Ident t.it), []⟩))]
        else []
      pure ([explicit] ++ beq ++ inhabited)
    | ⟨.ExpP id typ, _⟩ => do
      let ty ← create_typ typ
      pure [.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ ty)]
    | ⟨.DefP id ps typ, _⟩ => do
      let b ← defp_binder id ps typ
      pure [b]
    | q => error q.at_ ("only ExpP or TypP should be here 2, got: " ++ SpecTec.Il.Print.string_of_param ctx.print_cfg q))
  pure bss.flatten

/-- OCaml: the local `is_deconstruction` of `create_def_construct` (backend.ml:2501). -/
def is_deconstruction (ctx : Ctx) (arg : Arg) : Result Bool :=
  match arg with
  | ⟨.ExpA ⟨.VarE _, _, _⟩, _⟩ => pure false
  | ⟨.ExpA _, _⟩ => pure true
  | ⟨.TypA ⟨.VarT _ _, _⟩, _⟩ => pure false
  | ⟨.TypA _, _⟩ => pure true
  | ⟨.DefA _, _⟩ => pure false
  | _ => failwith ("only ExpA or TypA should be here" ++ SpecTec.Il.Print.string_of_arg ctx.print_cfg arg)

/-- `not (is_deconstruction arg)` on arguments where `is_deconstruction` succeeds (no OCaml counterpart: the
`List.mem` test of `create_clause`, see the header). -/
def is_passthrough_arg (arg : Arg) : Bool :=
  match arg with
  | ⟨.ExpA ⟨.VarE _, _, _⟩, _⟩ => true
  | ⟨.TypA ⟨.VarT _ _, _⟩, _⟩ => true
  | ⟨.DefA _, _⟩ => true
  | _ => false

/-- OCaml: the local `clause_deconstruction_list` of `create_def_construct` (backend.ml:2511). -/
def clause_deconstruction_list (ctx : Ctx) (clause : Clause) : Result (List Bool) :=
  match clause with
  | ⟨.DefD _ args _ _, _⟩ => args.mapM (is_deconstruction ctx)

/-- OCaml: the local `arg_to_lhs_pattern ~is_passthrough arg` of `create_clause` (backend.ml:2577), e.g.
`.mk_state s f`. Snoc / multi-element `CatE` patterns and iteration patterns are mis-rendered. -/
def arg_to_lhs_pattern (ctx : Ctx) (is_passthrough : Bool) (arg : Arg) : GenM Term :=
  if is_passthrough then pure (.Hole .Hole)
  else match arg with
    | ⟨.TypA t, _⟩ =>
      match t with
      | ⟨.VarT _x [], _⟩ => create_typ t
      | _ => failwith "only VarT should be here"
    | ⟨.ExpA exp, _⟩ =>
      match exp with
      | ⟨.CatE exp1 exp2, _, _⟩ => do
        -- CatE (ListE [e], rest) in IL means [e] ++ rest = e :: rest.
        let head_pat ← match exp1 with
          | ⟨.ListE [e], _, _⟩ => create_exp ctx e
          | _ => create_exp ctx exp1
        let t2 ← create_exp ctx exp2
        pure (.BinaryInfixFunApp (.Term head_pat) (.Ident "::") (.Term t2))
      | ⟨.IterE exp' _, _, _⟩ => create_exp ctx exp'
      | _ => create_exp ctx exp
    | _ => failwith "only TypA or ExpA should be here"

/-- The transformer `{ Il.Walk.base_transformer with transform_var_id = fun id -> { id with it = subst_func id.it } }`
(backend.ml:2669, 2679, 2744). -/
def rename_transformer (subst_func : String → String) : SpecTec.Il.Walk.Transformer Id :=
  { SpecTec.Il.Walk.base_transformer with transform_var_id := fun id => pure { id with it := subst_func id.it } }

/-- OCaml: the local `rename_il_vars` of `create_clause` (backend.ml:2667). -/
def rename_il_vars (subst_func : String → String) (exp : Exp) : Exp :=
  Id.run (SpecTec.Il.Walk.transform_exp (rename_transformer subst_func) exp)

/-- Rename the variables of premises (backend.ml:2682, 2749). -/
def rename_il_prems (subst_func : String → String) (prems : List Prem) : List Prem :=
  prems.map (fun p => Id.run (SpecTec.Il.Walk.transform_prem (rename_transformer subst_func) p))

/-- `try List.assoc id substs with Not_found -> id` (backend.ml:2662, 2743). -/
def subst_func_of (substs : List (String × String)) (id : String) : String :=
  (substs.lookup id).getD id

/-- OCaml: the local `create_clause` of `create_def_construct` (backend.ml:2539): one match arm
`| .mk_state s f => ((f.LOCALS)[v_localidx]!)`. -/
def create_clause (ctx : Ctx) (clause : Clause) (params_from_parent : List Quant)
    (param_ever_deconstructed_list : List Bool) : GenM (List Term × Term) := do
  let ⟨.DefD _quants args exp prems, _⟩ := clause
  let args_deconstructed_in_at_least_one_clause : List Arg ← do
    let pairs ← Lst.combine args param_ever_deconstructed_list
    pure (pairs.filterMap (fun p => if p.2 then some p.1 else none))
  -- `args_deconstructed_in_other_clauses_but_not_here`: only its `is_deconstruction` calls are observable (see
  -- the header for the `List.mem` test)
  let _args_that_are_not_deconstructed_here ← (args.filterM (fun a => do
    let b ← is_deconstruction ctx a
    pure !b) : Result (List Arg))
  let args_to_original_names_substs ← Lst.combine args params_from_parent
  -- Rename every non-deconstructed (pass-through VarE) arg to its parent param name.
  let substs : List (String × String) ← do
    let substs_arg_to_quant ← (args_to_original_names_substs.filterM (fun p => do
      let b ← is_deconstruction ctx p.1
      pure !b) : Result (List (Arg × Quant)))
    pure (substs_arg_to_quant.filterMap (fun p =>
      match p.1, p.2 with
      | ⟨.ExpA ⟨.VarE id, _, _⟩, _⟩, ⟨.ExpP qid _, _⟩ => some (id.it, qid.it)
      | ⟨.TypA ⟨.VarT id [], _⟩, _⟩, ⟨.TypP qid, _⟩ => some (id.it, qid.it)
      | _, _ => none))
  let subst_func := subst_func_of substs
  let renamed_exp := rename_il_vars subst_func exp
  let renamed_prems := rename_il_prems subst_func prems
  -- the result pair right to left: the body first
  let body_t ← create_exp ctx renamed_exp
  let body ← append_prems_to_term ctx body_t renamed_prems
  let pats ← args_deconstructed_in_at_least_one_clause.mapM (fun arg =>
    arg_to_lhs_pattern ctx (is_passthrough_arg arg) arg)
  pure (pats, body)

/-- OCaml: the local `create_match_term` of `create_def_construct` (backend.ml:2694): the scrutinees. -/
def create_match_term (ctx : Ctx) (params_from_parent : List Quant) (param_ever_deconstructed_list : List Bool) :
    Result (List Term) := do
  let pairs ← Lst.combine params_from_parent param_ever_deconstructed_list
  pairs.filterMapM (fun pk =>
    if !pk.2 then pure none
    else match pk.1 with
      | ⟨.ExpP id _, _⟩ => pure (some (Term.Ident id.it))
      | ⟨.TypP id, _⟩ => pure (some (Term.Ident id.it))
      | q => error q.at_ ("only ExpP or TypP should be here 3, got: " ++ SpecTec.Il.Print.string_of_param ctx.print_cfg q))

/-- OCaml: `create_def_construct` (backend.ml:2303): `def f (x : T) … : T' := match … with | … => …`. -/
def create_def_construct (ctx : Ctx) (def_ : Def) : DefM (List Command) :=
  match def_ with
  | ⟨.DecD id [] typ [⟨.DefD [] [] exp [], _⟩], _⟩ => do
    -- `def Ki : Nat := 1024`; record fields right to left: `body` first
    let body ← liftGen (create_exp ctx exp)
    let t ← (create_typ typ : Result Term)
    pure [.Def (.DefAsgn (commented_modifier ctx def_) id.it ([], some t) body)]
  | ⟨.DecD id params typ clauses, _⟩ => do
    let typp_names_needing_beq := (ctx.analysis.defs_needing_beq.lookup id.it).getD []
    let typp_names_needing_inhabited := (ctx.analysis.defs_needing_inhabited.lookup id.it).getD []
    let binders ← (params_as_binders ctx typp_names_needing_beq typp_names_needing_inhabited params : Result _)
    let rtyp ← (create_typ typ : Result Term)
    let signature : Opt_decl_sig := (binders, some rtyp)
    -- Drop clauses that can never be selected (subexpansion leftovers, e.g. cunpack); the OCaml prints the
    -- warnings for them here.
    let (clauses, warnings) := remove_overlapping_clauses clauses
    modify (fun s => { s with warnings := s.warnings ++ warnings })
    let all_clauses_deconstruction_list ← (clauses.mapM (clause_deconstruction_list ctx) : Result _)
    let param_ever_deconstructed_list ← (all_clauses_deconstruction_list.foldlM
      (fun acc decon => Lst.map2 (fun a d => a || d) acc decon)
      (List.replicate params.length false) : Result (List Bool))
    let match_terms ← (create_match_term ctx params param_ever_deconstructed_list : Result _)
    let cases ← liftGen (clauses.mapM (fun clause => create_clause ctx clause params param_ever_deconstructed_list))
    let body : Term ←
      if match_terms.isEmpty then do
        -- No param was ever deconstructed: no match; emit the body of the FIRST clause only,
        -- renaming its pass-through args to the outer param names.
        let c ← (Lst.hd clauses : Result Clause)
        let ⟨.DefD _ clause_args clause_exp clause_prems, _⟩ := c
        let pairs ← (Lst.combine clause_args params : Result _)
        let full_substs : List (String × String) := pairs.filterMap (fun p =>
          match p.1, p.2 with
          | ⟨.ExpA ⟨.VarE id, _, _⟩, _⟩, ⟨.ExpP qid _, _⟩ => if id.it != qid.it then some (id.it, qid.it) else none
          | ⟨.TypA ⟨.VarT id [], _⟩, _⟩, ⟨.TypP qid, _⟩ => if id.it != qid.it then some (id.it, qid.it) else none
          | _, _ => none)
        let subst_func := subst_func_of full_substs
        let renamed := rename_il_vars subst_func clause_exp
        let renamed_prems := rename_il_prems subst_func clause_prems
        liftGen (do
          let t ← create_exp ctx renamed
          append_prems_to_term ctx t renamed_prems)
      else pure (.Match match_terms cases)
    pure [.Def (.DefAsgn (commented_modifier ctx def_) id.it signature body)]
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed DefConstruct"

/-- OCaml: `create_opaque_construct` (backend.ml:2765): `opaque f (x : T) : T' := by first | exact
Inhabited.default | intros ; assumption`. -/
def create_opaque_construct (ctx : Ctx) (def_ : Def) : Result (List Command) :=
  match def_ with
  | ⟨.DecD id params typ [], _⟩ => do
    -- `(List.map … params, create_typ typ)`: tuple right to left
    let t ← create_typ typ
    let binders ← params.mapM (fun p => match p with
      | ⟨.TypP t, _⟩ => pure (_Params.BracketedBinder (.ExplicitParam ⟨.Ident_IOH t.it, []⟩ (.Type_ none)))
      | ⟨.ExpP id typ, _⟩ => do
        let ty ← create_typ typ
        pure (.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ ty))
      | q => error q.at_ ("only ExpP or TypP should be here 1, got: " ++ SpecTec.Il.Print.string_of_param ctx.print_cfg q))
    pure [.Opaque {
      modifier := commented_modifier ctx def_, id := id.it, signature := (binders, t),
      rhs := some opaque_def }]
  | ⟨.DecD id params typ _clauses, _⟩ => do
    let typp_names_needing_beq := (ctx.analysis.defs_needing_beq.lookup id.it).getD []
    let typp_names_needing_inhabited := (ctx.analysis.defs_needing_inhabited.lookup id.it).getD []
    let binders ← params_as_binders ctx typp_names_needing_beq typp_names_needing_inhabited params
    let t ← create_typ typ
    pure [.Opaque {
      modifier := commented_modifier ctx def_, id := id.it, signature := (binders, t),
      rhs := some opaque_def }]
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed OpaqueConstruct"

/-! ## Mutual groups and the dispatcher -/

/-- `is_inductive` of `create_mutual_construct` (backend.ml:2982). -/
def is_inductive_construct (ctx : Ctx) (d : Def) : Bool :=
  match get_top_level_construct_type ctx d with
  | .InductiveRelationConstruct | .InductiveTypeConstruct => true
  | _ => false

/-- The first `Inductive` of a command list (`List.find_map (function Inductive i -> Some i | _ -> None)`). -/
def find_inductive (cmds : List Command) : Option _Inductive :=
  cmds.findSome? (fun c => match c with | .Inductive i => some i | _ => none)

/-- The first `Structure` of a command list. -/
def find_structure (cmds : List Command) : Option _Structure :=
  cmds.findSome? (fun c => match c with | .Structure s => some s | _ => none)

mutual
/-- OCaml: `create_mutual_construct` (backend.ml:2955). wf-lemma RelDs are hoisted before the block; then by the
number of remaining members: none, one (no `mutual`), or a `mutual` of all inductives/structures (inductives first)
or of all defs/abbrevs (defs first); any other mixture produces NOTHING. -/
def create_mutual_construct (ctx : Ctx) (def_ : Def) : DefM (List Command) :=
  match def_ with
  | ⟨.RecD defs, _⟩ => do
    -- HintD entries carry no code-gen information
    let defs1 := defs.attach.filter (fun d => match d.1 with | ⟨.HintD _, _⟩ => false | _ => true)
    let (wf_lemma_defs, defs2) :=
      defs1.partition (fun d => get_top_level_construct_type ctx d.1 == .WfLemmaTheoremConstruct)
    let wf_lemma_theorems ← wf_lemma_defs.mapM (fun ⟨d, _⟩ => create_def ctx d)
    let rest ← match defs2 with
      | [] => pure []
      | [⟨d, _⟩] => create_def ctx d
      | _ => do
        let is_structure := fun d => get_top_level_construct_type ctx d == .StructureConstruct
        let is_def := fun d => get_top_level_construct_type ctx d == .DefConstruct
        let is_abbrev := fun d => get_top_level_construct_type ctx d == .AbbrevConstruct
        let all_inductive_or_structure := defs2.all (fun d => is_inductive_construct ctx d.1 || is_structure d.1)
        let all_abbrev_or_def := defs2.all (fun d => is_abbrev d.1 || is_def d.1)
        if all_inductive_or_structure then do
          let r1 ← defs2.mapM (fun ⟨d, _⟩ => create_def ctx d)
          let inductives := r1.filterMap find_inductive
          let r2 ← defs2.mapM (fun ⟨d, _⟩ => create_def ctx d)
          let structures := r2.filterMap find_structure
          let names := inductives.map (fun i => i.id) ++ structures.map (fun s => s.id)
          let deriving_ ← match inductives, structures with
            | ind :: _, _ => pure ind.deriving_
            | [], s :: _ => pure s.deriving_
            | [], [] => failwith "unreachable: all_inductive_or_structure with >1 members"
          let deceq ← liftGen (deceq_commands_for names deriving_)
          pure ([.Mutual (.MutualInductiveStructure inductives structures)] ++ deceq)
        else if all_abbrev_or_def then do
          let r1 ← defs2.mapM (fun ⟨d, _⟩ => create_def ctx d)
          let defs' := r1.filterMap (fun cmds => match cmds with | [.Def s] => some s | _ => none)
          let r2 ← defs2.mapM (fun ⟨d, _⟩ => create_def ctx d)
          let abbrevs := r2.filterMap (fun cmds => match cmds with | [.Abbrev i] => some i | _ => none)
          pure [.Mutual (.MutualDefAbbrev defs' abbrevs)]
        else pure []
    pure (wf_lemma_theorems.flatten ++ rest)
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed MutualConstruct"
termination_by (sizeOf def_, 0)
decreasing_by
  all_goals (apply Prod.Lex.left; have := List.sizeOf_lt_of_mem ‹_ ∈ defs›; simp; omega)

/-- OCaml: `create_def` (backend.ml:3052): dispatch on `get_top_level_construct_type`. -/
def create_def (ctx : Ctx) (def_ : Def) : DefM (List Command) :=
  match get_top_level_construct_type ctx def_ with
  | .AbbrevConstruct => (create_abbrev_construct ctx def_ : Result _)
  | .InductiveTypeConstruct => liftGen (create_inductive_type_construct ctx def_)
  | .StructureConstruct => liftGen (create_structure_construct ctx def_)
  | .TypeFamilyConstruct | .GrammarConstruct | .HintConstruct => pure []
  | .WfLemmaTheoremConstruct => liftGen (create_wf_lemma_theorem_construct ctx def_)
  | .InductiveRelationConstruct => liftGen (create_inductive_relation_construct ctx def_)
  | .DefConstruct => create_def_construct ctx def_
  | .OpaqueConstruct => (create_opaque_construct ctx def_ : Result _)
  | .MutualConstruct => create_mutual_construct ctx def_
termination_by (sizeOf def_, 1)
decreasing_by
  all_goals (apply Prod.Lex.right; omega)
end

/-! ## Script -/

/-- OCaml: `prologue` (backend.ml:3080). -/
def prologue : List Command := [list_ap, option_ap, rat_to_nat, splice]

/-- OCaml `List.sort_uniq compare` on ints (no OCaml counterpart as a name). -/
def sort_uniq_nat (l : List Nat) : List Nat :=
  (l.mergeSort (fun a b => a ≤ b)).eraseDups

/-- The script body once the usage is known (no OCaml counterpart: backend.ml:3095-3113 after `generated`). -/
def assemble_script (u : Usage) (generated : List Command) : Result _Script := do
  let forall_defs ← (sort_uniq_nat u.used_prem_arities).mapM make_forall_def
  let map_defs ← (sort_uniq_nat u.used_exp_arities).mapM make_map_def
  let omap_defs ← (sort_uniq_nat u.used_opt_arities).mapM make_omap_def
  -- `derive_deceq` is a command ExtendedDeriveDecEq.lean declares: import it only when used.
  pure { imports := if u.used_derive_deceq then ["ExtendedDeriveDecEq"] else [],
         commands := prologue ++ forall_defs ++ map_defs ++ omap_defs ++ generated }

/-- OCaml: `create_script` (backend.ml:3088): the whole IL script as a Lean script, or the exception the OCaml raises;
with the warnings the OCaml prints on stderr before returning or raising, in order. -/
def create_script (il : Script) (print_cfg : SpecTec.Il.Print.Config := {}) : Except Exn _Script × List Warning :=
  match analyze_whole_script il with
  | .error e => (.error e, [])
  | .ok analysis =>
    let ctx : Ctx := { analysis := analysis, print_cfg := print_cfg }
    -- the resets of the usage refs; generate all commands (side effects record the used arities)
    let (r, st) := (il.mapM (fun d => create_def ctx d)).run.run { usage := {}, warnings := [] }
    match r with
    | .error e => (.error e, st.warnings)
    | .ok generated => (assemble_script st.usage generated.flatten, st.warnings)

/-! ## Sanity lemmas -/

/-- Import law: the `ExtendedDeriveDecEq` import is present exactly when some `derive_deceq` was recorded. -/
theorem assemble_script_imports (u : Usage) (g : List Command) (s : _Script) (h : assemble_script u g = .ok s) :
    s.imports = (if u.used_derive_deceq then ["ExtendedDeriveDecEq"] else []) := by
  unfold assemble_script at h
  cases h1 : List.mapM make_forall_def (sort_uniq_nat u.used_prem_arities) <;>
  cases h2 : List.mapM make_map_def (sort_uniq_nat u.used_exp_arities) <;>
  cases h3 : List.mapM make_omap_def (sort_uniq_nat u.used_opt_arities) <;>
  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h <;>
  (try subst h) <;> rfl

/-- `sort_uniq_nat` keeps exactly the recorded arities (so every arity used during generation gets its helper
definition, and no other). -/
theorem sort_uniq_nat_mem (l : List Nat) (x : Nat) : x ∈ sort_uniq_nat l ↔ x ∈ l := by
  simp [sort_uniq_nat, List.mem_eraseDups, List.mem_mergeSort]

/-- The prologue always comes first. -/
theorem assemble_script_prologue (u : Usage) (g : List Command) (s : _Script) (h : assemble_script u g = .ok s) :
    ∃ rest, s.commands = prologue ++ rest := by
  unfold assemble_script at h
  cases h1 : List.mapM make_forall_def (sort_uniq_nat u.used_prem_arities) <;>
  cases h2 : List.mapM make_map_def (sort_uniq_nat u.used_exp_arities) <;>
  cases h3 : List.mapM make_omap_def (sort_uniq_nat u.used_opt_arities) <;>
  simp only [h1, h2, h3, bind, Except.bind, pure, Except.pure, reduceCtorEq, Except.ok.injEq] at h <;>
  (try subst h) <;> exact ⟨_, by simp only [List.append_assoc]; rfl⟩

/-- Hints, grammars and type families produce no command. -/
theorem create_def_hint (ctx : Ctx) (h : Hintdef) (at_ : Region) (s : St) :
    (create_def ctx ⟨.HintD h, at_⟩).run.run s = (.ok [], s) := by
  rw [create_def]
  simp [get_top_level_construct_type]
  rfl

theorem is_passthrough_arg_iff (ctx : Ctx) (a : Arg) (b : Bool) (h : is_deconstruction ctx a = .ok b) :
    is_passthrough_arg a = !b := by
  unfold is_deconstruction at h
  split at h <;> simp_all [is_passthrough_arg, failwith, throw, throwThe, MonadExceptOf.throw] <;>
    (try (cases h; rfl)) <;> (try (subst h; rfl))

end SpecTec.Backend.Lean.Backend
