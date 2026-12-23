/-
Port of `spectec/src/backend-lean/backend.ml`, part 3 of 4: from `create_typcase` to
`create_inductive_relation_construct` (constructors of inductive types, duplicate-clause removal, the top-level
classification, comments, abbreviations, inductive types, structures, well-formedness theorems, inductive relations).

Effects: as in `Backend/Exp.lean`. `remove_overlapping_clauses` is pure: no IL evaluation (the OCaml global
`il_env` and the use of `Il.Eval` are gone); the warnings that the OCaml prints on stderr while it runs are returned
with its result (`Warning`), and `create_def_construct` collects them in the state of `create_script`.

Deviations
* `create_typcase`: the two local `Hashtbl`s (`counts`, `seen`) are `dedup_binder_names`, a pure function on the
  list of binder names computed before the binders' types are translated (the hash tables only depend on the names,
  and the types are translated in the same list order, so the order of exceptions is unchanged).
* `remove_overlapping_clauses`: `Util.Error.print_warn` (stderr) is a `Warning` in the second component of the result,
  in the order of the OCaml prints.
* `create_wf_lemma_theorem_construct`: OCaml `h.hintexp.it = BoolE true` (an EL expression) is
  `h.hintexp == .BoolE true` (`Il.Ast.HintExp`: the JSON keeps exactly this much of a hint expression).
-/
import SpecTec.Backend.Lean.Backend.Prem
import SpecTec.Il.Eq
import SpecTec.Middlend.Hintids

namespace SpecTec.Backend.Lean.Backend
open SpecTec.Util.Source SpecTec.Util.Monad SpecTec.Util.Lib
open SpecTec.Util.Error (Exn Result failwith)
open SpecTec.Il.Ast
open SpecTec.Backend.Lean.Lean_ast SpecTec.Backend.Lean.Lean_builder SpecTec.Backend.Lean.Lean_utils
open SpecTec.Backend.Lean.Whole_file_analyses

/-- The binder names of `create_typcase` (OCaml: the `counts`/`seen` hash tables of backend.ml:1559-1572): a name
that occurs more than once becomes `name_0`, `name_1`, … in order of occurrence. -/
def dedup_binder_names (ids : List String) : List String :=
  go [] ids
where
  go (seen : List (String × Nat)) : List String → List String
    | [] => []
    | x :: xs =>
      if ids.count x > 1 then
        let k := (seen.lookup x).getD 0
        (x ++ "_" ++ toString k) :: go ((x, k + 1) :: seen) xs
      else x :: go seen xs

/-- OCaml: the local `name_of_typ` of `create_typcase` (backend.ml:1580): the binder name of a single unnamed
payload (`v_` + this). -/
def name_of_typ (t : Typ) : String :=
  match t with
  | ⟨.VarT id _, _⟩ => id.it
  | ⟨.BoolT, _⟩ => "bool"
  | ⟨.NumT _, _⟩ => "num"
  | ⟨.TextT, _⟩ => "text"
  | ⟨.TupT _, _⟩ => "pair"
  | ⟨.IterT t' _, _⟩ => name_of_typ t'
termination_by sizeOf t

/-- OCaml: `create_typcase parent_type parent_params typcase` (backend.ml:1496), e.g.
`| mk_vec (X_lst : List X) (v_n : n) : vec X`. Case quantifiers, premises and hints are dropped (the job of
Undep's `wf_X` relations). -/
def create_typcase (parent_type : SpecTec.Il.Ast.Ident) (parent_params : List Quant) (typcase : Typcase) :
    Result _Inductive_case := do
  let mixop := typcase.1
  let typ := typcase.2.1.1
  let inductive_type_with_params_applied ← create_inductive_type_with_params_applied parent_type parent_params
  let params_from_typ : List _Params ← match typ with
    | ⟨.TupT id_typ_list, _⟩ => do
      let names := dedup_binder_names (id_typ_list.map (fun p => p.1.it))
      (names.zip (id_typ_list.map (fun p => p.2))).mapM (fun nt => do
        let ty ← create_typ nt.2
        pure (_Params.BracketedBinder (.ExplicitParam ⟨.Ident_IOH nt.1, []⟩ ty)))
    | _ => do
      -- A single unnamed payload is not wrapped in a 1-tuple
      let ty ← create_typ typ
      pure [_Params.BracketedBinder (.ExplicitParam ⟨.Ident_IOH ("v_" ++ name_of_typ typ), []⟩ ty)]
  -- record `{modifier; id; signature}` right to left: `mixop_to_id` last
  let id ← mixop_to_id mixop
  pure { modifier := empty_modifier, id := id, signature := (params_from_typ, some inductive_type_with_params_applied) }

/-- A warning of the backend (no OCaml counterpart as a type): OCaml prints it on stderr at once
(`Util.Error.print_warn at_ msg`, i.e. `"<region>: warning: <msg>"`); the port returns the warnings in the order of
the OCaml prints and `Main.lean` prints them. -/
structure Warning where
  at_ : Region
  msg : String
  deriving DecidableEq, Repr, Inhabited

/-- OCaml: the local `shadows` of `remove_overlapping_clauses` (backend.ml:1672): `k` shadows `c` iff their arguments
are equal (`Il.Eq.eq_arg`) and `k` has no premises or the same premises (`Il.Eq.eq_prem`) as `c`. -/
def shadows (k c : Clause) : Bool :=
  let ⟨.DefD _ args_k _ prems_k, _⟩ := k
  let ⟨.DefD _ args_c _ prems_c, _⟩ := c
  SpecTec.Il.Eq.eq_list SpecTec.Il.Eq.eq_arg args_k args_c
    && (prems_k.isEmpty || SpecTec.Il.Eq.eq_list SpecTec.Il.Eq.eq_prem prems_k prems_c)

/-- The text of the warning for a clause dropped because `k` shadows it with a different right-hand side (no OCaml
counterpart as a function: the message of backend.ml:1686-1688). -/
def clause_dropped_msg (k : Clause) : String :=
  "clause dropped: it has the same arguments as the clause at " ++ string_of_region k.at_
    ++ " but a different right-hand side, and can never be selected"

/-- OCaml: the local `keep` of `remove_overlapping_clauses` (backend.ml:1678), on the pair (kept clauses, warnings
printed so far): `c` is kept iff no kept clause shadows it; when one does (the first, `List.find_opt`) and their
right-hand sides are not equal (`Il.Eq.eq_exp`), the OCaml prints a warning. -/
def keep (acc : List Clause × List Warning) (c : Clause) : List Clause × List Warning :=
  match acc.1.find? (fun k => shadows k c) with
  | none => (acc.1 ++ [c], acc.2)
  | some k =>
    let ⟨.DefD _ _ exp_k _, _⟩ := k
    let ⟨.DefD _ _ exp_c _, _⟩ := c
    if !(SpecTec.Il.Eq.eq_exp exp_k exp_c) then (acc.1, acc.2 ++ [{ at_ := c.at_, msg := clause_dropped_msg k }])
    else acc

/-- OCaml: `remove_overlapping_clauses` (backend.ml:1671): drop the clauses of a function definition that can never be
selected. Function clauses are tried in order, the first match wins and a failing premise falls through; so a clause
whose arguments equal those of an earlier clause that has no premises, or the same premises, can never be selected.
The clauses are processed in order and a clause is dropped iff an earlier KEPT clause shadows it (`shadows`).
Equality is syntactic (`Il.Eq`), quantifiers are ignored, nothing is evaluated (so `Il.Eval` / `Il.Env` are not used,
which also removes the hang of audit finding C4). A dropped clause whose right-hand side is syntactically different
from that of the clause shadowing it gets a warning (second component, in order); the two may still be equal after
evaluation, as for `$cunpack` in wasm 3.0.

In practice the clauses that get here have no premises, only `-- otherwise` (`ElsePr`) or only let premises
(`LetPr`): DefToRel turns a function with other premises into a relation, and an axiom becomes an `opaque`. Neither
kind is a guard in the output (`append_prems_to_term` drops `ElsePr` and renders `LetPr` as `let`), so the rendered
`match` takes the first arm whose pattern matches, in IL order: that is why a shadowed clause is never selected. The
rule is sound but not complete: kept clauses can still be redundant match arms, e.g. a clause after an `-- otherwise`
clause with the same arguments (`ElsePr` counts as a premise here) or clauses whose arguments differ only in variable
names. And when no parameter is ever deconstructed, `create_def_construct` renders only the first clause and drops the
others without a warning; this rule does not cover that. -/
def remove_overlapping_clauses (clauses : List Clause) : List Clause × List Warning :=
  clauses.foldl keep ([], [])

/-- OCaml: `type top_level_construct_type` (backend.ml:1705): what `create_def` renders a definition as. -/
inductive Top_level_construct_type where
  | AbbrevConstruct             -- TypD -> AliasT:     `abbrev X := ...`
  | InductiveTypeConstruct      -- TypD -> VariantT:   `inductive X where ...`
  | InductiveRelationConstruct  -- RelD, not a wf-lemma: `inductive X : ... -> Prop where ...`
  | StructureConstruct          -- TypD -> StructT:    `structure X where ...`
  | TypeFamilyConstruct         -- TypD, none of the above -- create_def emits no command
  | WfLemmaTheoremConstruct     -- RelD tagged wf-lemma-rel/wf-lemma-func: `theorem X ... := by sorry`
  | DefConstruct                -- DecD with clauses, not a temporarily_axioms fallback: `def X ... := ...`
  | OpaqueConstruct             -- DecD with no clauses, or a temporarily_axioms fallback: `opaque X ... := ...`
  | MutualConstruct             -- RecD: `mutual ... end`
  | GrammarConstruct            -- GramD -- create_def emits no command
  | HintConstruct               -- HintD -- carries no code-gen information
  deriving DecidableEq, Repr, Inhabited

/-- OCaml: `get_top_level_construct_type` (backend.ml:1718): the single classifier (case order matters). -/
def get_top_level_construct_type (ctx : Ctx) (def_ : Def) : Top_level_construct_type :=
  match def_ with
  | ⟨.TypD _ _ [⟨.InstD _ _ ⟨.AliasT _, _⟩, _⟩], _⟩ => .AbbrevConstruct
  | ⟨.TypD _ _ [⟨.InstD _ _ ⟨.VariantT _, _⟩, _⟩], _⟩ => .InductiveTypeConstruct
  | ⟨.TypD _ _ [⟨.InstD _ _ ⟨.StructT _, _⟩, _⟩], _⟩ => .StructureConstruct
  | ⟨.TypD _ _ _, _⟩ => .TypeFamilyConstruct
  | ⟨.RecD _, _⟩ => .MutualConstruct
  | ⟨.RelD id _ _ _ _, _⟩ =>
    if Hint_index.has_hint ctx.analysis.hints SpecTec.Middlend.Hintids.wf_rel_id id.it
      || Hint_index.has_hint ctx.analysis.hints SpecTec.Middlend.Hintids.wf_func_id id.it
    then .WfLemmaTheoremConstruct
    else .InductiveRelationConstruct
  | ⟨.DecD id _ _ clauses, _⟩ =>
    if Hint_index.has_hint ctx.analysis.hints SpecTec.Middlend.Hintids.builtin_hint_id id.it
      || Hint_index.has_hint ctx.analysis.hints SpecTec.Middlend.Hintids.axiom_hint_id id.it
    then .OpaqueConstruct
    else match clauses with
      | [] => .OpaqueConstruct
      | _ => .DefConstruct
  | ⟨.HintD _, _⟩ => .HintConstruct
  | ⟨.GramD _ _ _ _, _⟩ => .GrammarConstruct

/-- OCaml: `comment_desc_def` (backend.ml:1742): a short label of the construct (as the Rocq backend's). -/
def comment_desc_def (ctx : Ctx) (def_ : Def) : String :=
  match get_top_level_construct_type ctx def_ with
  | .AbbrevConstruct => "Type Alias Definition"
  | .InductiveTypeConstruct => "Inductive Type Definition"
  | .InductiveRelationConstruct => "Inductive Relations Definition"
  | .StructureConstruct => "Record Creation Definition"
  | .TypeFamilyConstruct => "Type Family Definition"
  | .WfLemmaTheoremConstruct => "Well-Formedness Theorem"
  | .DefConstruct => "Auxiliary Definition"
  | .OpaqueConstruct => "Axiom Definition"
  | .MutualConstruct => "Mutual Recursion"
  | .GrammarConstruct => "Grammar Production Definition"
  | .HintConstruct => "Hint Definition"

/-- OCaml: `create_comment` (backend.ml:1763): `"<desc> at: <region>"`. -/
def create_comment (ctx : Ctx) (def_ : Def) : Option Doc_comment :=
  some (comment_desc_def ctx def_ ++ " at: " ++ string_of_region def_.at_)

/-- `{ empty_modifier with comment = create_comment def }` (no OCaml counterpart as a name). -/
def commented_modifier (ctx : Ctx) (def_ : Def) : Decl_modifier :=
  { empty_modifier with comment := create_comment ctx def_ }

/-- OCaml: `create_abbrev_construct` (backend.ml:1766): `abbrev X : Type := t` (TypD params ignored). -/
def create_abbrev_construct (ctx : Ctx) (def_ : Def) : Result (List Command) :=
  match def_ with
  | ⟨.TypD id _params [⟨.InstD _quants _args ⟨.AliasT t, _⟩, _⟩], _⟩ => do
    let body ← create_typ t
    pure [.Abbrev (.AbbrevAsgn (commented_modifier ctx def_) id.it ([], some (.Type_ none)) body)]
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed AbbrevConstruct"

/-- OCaml: the local `create_typ_binder` of `create_inductive_type_construct` (backend.ml:1785): `(X : Type)`. -/
def create_typ_binder (quant : Quant) : Result _Params :=
  match quant with
  | ⟨.TypP id, _⟩ => pure (.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ (.Type_ none)))
  | _ => failwith "only TypP should be here"

/-- OCaml: `create_inductive_type_construct` (backend.ml:1780). -/
def create_inductive_type_construct (ctx : Ctx) (def_ : Def) : GenM (List Command) :=
  match def_ with
  | ⟨.TypD id params [⟨.InstD _quants _args ⟨.VariantT ts, _⟩, _⟩], _⟩ => do
    let deriving_ ← (deriving_of_id ctx id : GenM _Deriving)
    -- `Inductive {…} :: deceq_commands_for [id.it] deriving`: right to left; record fields right to left
    -- in declaration order (`cases` before `signature`)
    let deceq ← deceq_commands_for [id.it] deriving_
    let cases ← (ts.mapM (create_typcase id params) : Result (List _Inductive_case))
    let binders ← (params.mapM create_typ_binder : Result (List _Params))
    pure (.Inductive {
      modifier := commented_modifier ctx def_, id := id.it,
      signature := (binders, some (.Type_ none)), cases := cases, deriving_ := deriving_ } :: deceq)
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed InductiveTypeConstruct"

/-- OCaml: the local `create_struct_field` of `create_structure_construct` (backend.ml:1814). -/
def create_struct_field (typfield : Typfield) : Result Struct_field := do
  let ty ← create_typ typfield.2.1.1
  pure (.StructSimpleBinder empty_modifier (SpecTec.Xl.Atom.to_string typfield.1) ([], some ty))

/-- OCaml: the local `is_composable_field_type` of `create_structure_construct` (backend.ml:1862). -/
def is_composable_field_type (ctx : Ctx) (typ : Typ) : Bool :=
  match typ with
  | ⟨.IterT _ _, _⟩ => true
  | ⟨.VarT id [], _⟩ => ctx.analysis.types_needing_append_instances.contains id.it
  | _ => false

/-- OCaml: the local `append_term_for` of `create_structure_construct` (backend.ml:1886). Option fields:
`Option.orElse a (fun _ => b)` (LEFT-biased, although the OCaml comment says "b overrides a"). -/
def append_term_for (typ : Typ) (a b : Term) : Result Term :=
  match typ with
  | ⟨.IterT _ .Opt, _⟩ =>
    pure (.FunApp (.DotProj (.Ident "Option") (.Ident "orElse")) ⟨.Term a, [.Term (.Lambda ⟨.Hole_FB, []⟩ b)]⟩)
  | ⟨.IterT _ _, _⟩ => pure (.BinaryInfixFunApp (.Term a) (.Ident "++") (.Term b))   -- List/List1/ListN
  | ⟨.VarT _ _, _⟩ => pure (.BinaryInfixFunApp (.Term a) (.Ident "++") (.Term b))    -- nested composable struct
  | _ => failwith "unreachable — is_composable_field_type already checked"

/-- OCaml: the local `create_appended_field` of `create_structure_construct` (backend.ml:1882). Record fields
right to left: `term` before `l_val`. -/
def create_appended_field (typfield : Typfield) : Result Struct_inst_field := do
  let field_name := SpecTec.Xl.Atom.to_string typfield.1
  let t ← append_term_for typfield.2.1.1 (.DotProj (.Ident "arg1") (.Ident field_name))
    (.DotProj (.Ident "arg2") (.Ident field_name))
  let l ← create_atom typfield.1
  pure (.AssignedField (.Ident_SILV l) false t)

/-- OCaml: `create_structure_construct` (backend.ml:1810): `structure X where MKX :: F : T …` (+ deriving, maybe
`derive_deceq`, and for records used with `++`: `def append_X` + `instance : Append X`). -/
def create_structure_construct (ctx : Ctx) (def_ : Def) : GenM (List Command) :=
  match def_ with
  | ⟨.TypD id _params [⟨.InstD _quants _args ⟨.StructT ts, _⟩, _⟩], _⟩ => do
    let fields ← (ts.mapM create_struct_field : Result (List Struct_field))
    let deriving_ ← (deriving_of_id ctx id : GenM _Deriving)
    let typ_struct : Command := .Structure {
      modifier := commented_modifier ctx def_, id := id.it, binders := [], universe_ := none,
      constructor := some (empty_modifier, "MK" ++ id.it),   -- following previous version
      fields := fields, deriving_ := deriving_ }
    let deceq_cmds ← deceq_commands_for [id.it] deriving_
    if !ctx.analysis.types_needing_append_instances.contains id.it then
      pure (typ_struct :: deceq_cmds)
    else do
      let all_fields_are_composable := ts.all (fun tf => is_composable_field_type ctx tf.2.1.1)
      let append_func : Command ←
        if !all_fields_are_composable then
          failwith ("Cannot create append function for type " ++ id.it ++ " because not all fields are composable.")
        else do
          let struct_type : Term := .Ident id.it
          let appended_fields ← (ts.mapM (fun tf => (create_appended_field tf : GenM Struct_inst_field)))
          pure (.Def (.DefStruct (commented_modifier ctx def_) ("append_" ++ id.it)
            ([.BracketedBinder (.ExplicitParam ⟨.Ident_IOH "arg1", [.Ident_IOH "arg2"]⟩ struct_type)],
              some struct_type)
            appended_fields))
      let append_instance : Command := .Instance {
        modifier := commented_modifier ctx def_, priority := none, id := none,
        signature := ([], .FunApp (.Ident "Append") ⟨.Term (.Ident id.it), []⟩),
        body := [.AssignedField (.Ident_SILV "append") false (.Ident ("append_" ++ id.it))] }
      pure ([typ_struct] ++ deceq_cmds ++ [append_func, append_instance])
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed StructureConstruct"

/-- OCaml: the parameter-type list `List.map (fun p -> match p.it with ExpP (_, typ) -> create_typ typ | _ ->
failwith "only ExpP should be here") params` of a `DefP` binder (backend.ml:2043, 2119, 2439, 2926). -/
def defp_param_types (params : List Param) : Result (List Term) :=
  params.mapM (fun p => match p with
    | ⟨.ExpP _ typ, _⟩ => create_typ typ
    | _ => failwith "only ExpP should be here")

/-- The binder `(f : T₁ → … → t)` of a `DefP` (no OCaml counterpart as a name; backend.ml:2042-2050 and the three
other copies). `create_curried_func (param_types @ [create_typ typ])`: the parameter types first. -/
def defp_binder (id : SpecTec.Il.Ast.Ident) (params : List Param) (typ : Typ) : Result _Params := do
  let param_types ← defp_param_types params
  let t ← create_typ typ
  let f ← create_curried_func (param_types ++ [t])
  pure (.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ f))

/-- OCaml: `create_wf_lemma_theorem_construct` (backend.ml:1971): the Undep hack of a lemma smuggled in as a
relation: `theorem fzero_is_wf (v_N : N) (ret_val : fN) : ret_val = (fzero v_N) → wf_fN v_N ret_val := sorry`
(or an `axiom` when a wf hint says `true`). -/
def create_wf_lemma_theorem_construct (ctx : Ctx) (def_ : Def) : GenM (List Command) :=
  match def_ with
  | ⟨.RelD id _quants _mixop _typ rules, _⟩ => do
    let is_axiom : Bool :=
      let wf_rel_hint := Hint_index.get_hint ctx.analysis.hints SpecTec.Middlend.Hintids.wf_rel_id id.it
      let wf_func_hint := Hint_index.get_hint ctx.analysis.hints SpecTec.Middlend.Hintids.wf_func_id id.it
      let is_true : Hint → Bool := fun h => h.hintexp == .BoolE true
      let wf_rel_is_axiom := wf_rel_hint.map is_true
      let wf_func_is_axiom := wf_func_hint.map is_true
      [wf_rel_is_axiom, wf_func_is_axiom].any (fun e => e == some true)
    let rule ← match rules with
      | [rule] => pure rule
      | _ => failwith "wf-lemma relation should have exactly one rule"
    let ⟨.RuleD _rule_id rule_quants _rule_mixop _rule_exp rule_prems, _⟩ := rule
    -- `(List.map … rule_quants, Premises (List.map create_prem rule_prems))`: tuple right to left
    let prems ← rule_prems.mapM (fun p => create_prem ctx p)
    let binders ← (rule_quants.mapM (fun q => match q with
      | ⟨.ExpP id typ, _⟩ => do
        let ty ← create_typ typ
        pure (_Params.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ ty))
      | ⟨.TypP id, _⟩ => pure (.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ (.Type_ none)))
      | ⟨.DefP id params typ, _⟩ => defp_binder id params typ
      | _ => failwith "only ExpP, TypP, and DefP should be here") : GenM (List _Params))
    let signature : Decl_sig := (binders, .Premises prems)
    if is_axiom then pure [.Axiom { id := id.it, signature := signature }]
    else pure [.Theorem {
      modifier := commented_modifier ctx def_, id := id.it, signature := signature,
      proof := .Sorry }]
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed WfLemmaTheoremConstruct"

/-- OCaml: the local `create_relations_inductive_type` of `create_inductive_relation_construct` (backend.ml:2153):
`List Nat → Nat → Prop`. -/
def create_relations_inductive_type (typ : Typ) : Result Term :=
  match typ with
  | ⟨.TupT [], _⟩ => pure (.Ident "Prop")
  | ⟨.TupT id_typ_list, _⟩ => do
    let types ← id_typ_list.mapM (fun p => create_typ p.2)
    create_curried_func (types ++ [.Ident "Prop"])
  | _ => do   -- VarT | BoolT | NumT | TextT | IterT
    let t ← create_typ typ
    pure (.FunType t (.Ident "Prop"))

/-- OCaml: the local `quant_id` of `create_relations_inductive_case` (backend.ml:2192). -/
def quant_id (q : Quant) : String :=
  match q with
  | ⟨.ExpP id _, _⟩ | ⟨.TypP id, _⟩ | ⟨.DefP id _ _, _⟩ | ⟨.GramP id _ _, _⟩ => id.it

/-- OCaml: the local `create_relations_inductive_case` (backend.ml:2164), e.g.
`| fun_sum_case_1 (v_n : Nat) (n'_lst : List Nat) (var_0 : Nat) : fun_sum n'_lst var_0 → fun_sum ([v_n] ++ n'_lst)
(v_n + var_0)`. -/
def create_relations_inductive_case (ctx : Ctx) (rule : Rule) (rel_id : SpecTec.Il.Ast.Ident)
    (quants_from_parent : List Quant) : GenM _Inductive_case :=
  match rule with
  | ⟨.RuleD id quants _mixop exp prems, _⟩ => do
    let parent_ids := quants_from_parent.map quant_id
    -- quantifiers already declared by the enclosing RelD's own header are not redeclared per case
    let quants_not_in_parent := quants.filter (fun q => !parent_ids.contains (quant_id q))
    let params_from_args ← (quants_not_in_parent.filterMapM (fun q => match q with
      | ⟨.ExpP id typ, _⟩ => do
        let ty ← create_typ typ
        pure (some (_Params.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ ty)))
      | ⟨.TypP id, _⟩ => pure (some (.BracketedBinder (.ExplicitParam ⟨.Ident_IOH id.it, []⟩ (.Type_ none))))
      | ⟨.DefP _ _ _, _⟩ => pure none
      | _ => failwith "only ExpP should be here") : GenM (List _Params))
    let exp_with_rel_id_prepended : Term ← do
      let mixop_args : List Term ← match exp with
        | ⟨.TupE exps, _, _⟩ => exps.mapM (fun x => create_exp ctx x)
        | x => do let t ← create_exp ctx x; pure [t]
      -- Lean 4 parametric inductives need their parameters explicitly in constructor conclusions.
      let parent_param_args : List Term := quants_from_parent.filterMap (fun q => match q with
        | ⟨.DefP id _ _, _⟩ | ⟨.TypP id, _⟩ => some (Term.Ident id.it)
        | _ => none)
      let nel ← NonEmptyList.from_list_unsafe ((parent_param_args ++ mixop_args).map Argument.Term)
      pure (.FunApp (.Ident rel_id.it) nel)
    let concl ← append_prems_to_prop ctx exp_with_rel_id_prepended prems
    -- Prepend the relation's own name only to cases that collide with a same-named case in a sibling relation
    -- of the same `mutual` block.
    let this_rel_collisions := (ctx.analysis.colliding_relation_case_names.lookup rel_id.it).getD []
    let case_id := if this_rel_collisions.contains id.it then rel_id.it ++ "_" ++ id.it else id.it
    pure { modifier := empty_modifier, id := case_id, signature := (params_from_args, some concl) }

/-- OCaml: `create_inductive_relation_construct` (backend.ml:2081):
`inductive R (X : Type) [BEq X] [Inhabited X] (f : A → B) : T1 → … → Tn → Prop where …`. -/
def create_inductive_relation_construct (ctx : Ctx) (def_ : Def) : GenM (List Command) :=
  match def_ with
  | ⟨.RelD id quants _mixop typ rules, _⟩ => do
    let typp_names_needing_beq := (ctx.analysis.defs_needing_beq.lookup id.it).getD []
    let typp_names_needing_inhabited := (ctx.analysis.defs_needing_inhabited.lookup id.it).getD []
    let signature ← (quants.mapM (fun q => match q with
      | ⟨.DefP id params typ, _⟩ => do
        let b ← defp_binder id params typ
        pure [b]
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
      | _ => failwith "only DefP and TypP should be here") : GenM (List (List _Params)))
    -- record fields right to left in declaration order: `deriving`, `cases`, then `signature`'s result type
    let deriving_ ← (deriving_of_id ctx id : GenM _Deriving)
    let cases ← rules.mapM (fun rule => create_relations_inductive_case ctx rule id quants)
    let rel_typ ← (create_relations_inductive_type typ : GenM Term)
    pure [.Inductive {
      modifier := commented_modifier ctx def_, id := id.it,
      signature := (signature.flatten, some rel_typ), cases := cases, deriving_ := deriving_ }]
  | _ => failwith "unreachable: get_top_level_construct_type already confirmed InductiveRelationConstruct"

/-! ## Sanity lemmas -/

example : dedup_binder_names ["_", "x", "_", "y", "x", "_"] = ["__0", "x_0", "__1", "y", "x_1", "__2"] := by decide

/-- Names that occur once are kept unchanged. -/
theorem dedup_binder_names_nodup (ids : List String) (h : ids.Nodup) : dedup_binder_names ids = ids := by
  unfold dedup_binder_names
  suffices ∀ seen (l : List String), (∀ x ∈ l, ids.count x ≤ 1) → dedup_binder_names.go ids seen l = l by
    exact this [] ids (fun x _ => List.nodup_iff_count.mp h x)
  intro seen l hl
  induction l generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have hx := hl x (by simp)
    simp only [dedup_binder_names.go, show ¬ (ids.count x > 1) by omega, ite_false]
    rw [ih seen (fun y hy => hl y (by simp [hy]))]

/-- The classifier never says `MutualConstruct` for anything but a `RecD`. -/
theorem get_top_level_construct_type_mutual (ctx : Ctx) (d : Def)
    (h : get_top_level_construct_type ctx d = .MutualConstruct) : ∃ ds at_, d = ⟨.RecD ds, at_⟩ := by
  unfold get_top_level_construct_type at h
  split at h <;> (try split at h) <;> (try split at h) <;> simp_all

/-- A `DecD` without clauses is always rendered as an `opaque`. -/
theorem get_top_level_construct_type_decd_nil (ctx : Ctx) (id : SpecTec.Il.Ast.Ident) ps t at_ :
    get_top_level_construct_type ctx ⟨.DecD id ps t [], at_⟩ = .OpaqueConstruct := by
  simp [get_top_level_construct_type]

/-- `keep` either leaves the kept clauses alone, or appends `c`, which no kept clause shadows. -/
theorem keep_fst (acc : List Clause × List Warning) (c : Clause) :
    (keep acc c).1 = acc.1 ∨ ((keep acc c).1 = acc.1 ++ [c] ∧ ∀ k ∈ acc.1, shadows k c = false) := by
  unfold keep
  split
  · rename_i h
    exact Or.inr ⟨rfl, fun k hk => by simpa using List.find?_eq_none.mp h k hk⟩
  · rename_i k _
    obtain ⟨⟨_, _, _, _⟩, _⟩ := k
    obtain ⟨⟨_, _, _, _⟩, _⟩ := c
    simp only
    split <;> exact Or.inl rfl

/-- When `keep` leaves the kept clauses alone, a kept clause shadows `c`. -/
theorem keep_dropped (acc : List Clause × List Warning) (c : Clause) (h : (keep acc c).1 = acc.1) :
    ∃ k ∈ acc.1, shadows k c = true := by
  unfold keep at h
  split at h
  · simp at h
  · rename_i k hk
    exact ⟨k, List.mem_of_find?_eq_some hk, List.find?_some (p := fun k => shadows k c) hk⟩

/-- No clauses, nothing kept, no warnings. -/
theorem remove_overlapping_clauses_nil : remove_overlapping_clauses [] = ([], []) := rfl

/-- The kept clauses are a subsequence of the input. -/
theorem remove_overlapping_clauses_sublist (clauses : List Clause) :
    (remove_overlapping_clauses clauses).1.Sublist clauses := by
  suffices h : ∀ (pre : List Clause) (acc : List Clause × List Warning), acc.1.Sublist pre →
      (clauses.foldl keep acc).1.Sublist (pre ++ clauses) from h [] ([], []) List.Sublist.slnil
  induction clauses with
  | nil => intro pre acc h; simpa using h
  | cons c cs ih =>
    intro pre acc h
    rw [List.foldl_cons, show pre ++ c :: cs = (pre ++ [c]) ++ cs by simp]
    apply ih
    rcases keep_fst acc c with h' | ⟨h', _⟩
    · rw [h']; exact h.trans (List.sublist_append_left pre [c])
    · rw [h']; exact h.append (List.Sublist.refl [c])

/-- No kept clause is shadowed by an earlier kept clause. -/
theorem remove_overlapping_clauses_pairwise (clauses : List Clause) :
    (remove_overlapping_clauses clauses).1.Pairwise (fun k c => shadows k c = false) := by
  suffices h : ∀ (acc : List Clause × List Warning), acc.1.Pairwise (fun k c => shadows k c = false) →
      (clauses.foldl keep acc).1.Pairwise (fun k c => shadows k c = false) from h ([], []) List.Pairwise.nil
  induction clauses with
  | nil => intro acc h; exact h
  | cons c cs ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    rcases keep_fst acc c with h' | ⟨h', hn⟩
    · rw [h']; exact h
    · rw [h', List.pairwise_append]
      exact ⟨h, List.pairwise_singleton _ _, fun k hk c' hc' => by simp at hc'; subst hc'; exact hn k hk⟩

/-- Every clause of the input is kept or shadowed by a kept clause. -/
theorem remove_overlapping_clauses_covers (clauses : List Clause) :
    ∀ c ∈ clauses, c ∈ (remove_overlapping_clauses clauses).1 ∨
      ∃ k ∈ (remove_overlapping_clauses clauses).1, shadows k c = true := by
  suffices h : ∀ (pre : List Clause) (acc : List Clause × List Warning),
      (∀ c ∈ pre, c ∈ acc.1 ∨ ∃ k ∈ acc.1, shadows k c = true) →
      ∀ c ∈ pre ++ clauses, c ∈ (clauses.foldl keep acc).1 ∨
        ∃ k ∈ (clauses.foldl keep acc).1, shadows k c = true by
    simpa [remove_overlapping_clauses] using h [] ([], []) (by simp)
  induction clauses with
  | nil => intro pre acc h; simpa using h
  | cons c cs ih =>
    intro pre acc h
    rw [List.foldl_cons, show pre ++ c :: cs = (pre ++ [c]) ++ cs by simp]
    apply ih
    have hsub : ∀ x ∈ acc.1, x ∈ (keep acc c).1 := by
      rcases keep_fst acc c with h' | ⟨h', _⟩
      · rw [h']; exact fun x hx => hx
      · rw [h']; exact fun x hx => List.mem_append_left _ hx
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases h x hx with h1 | ⟨k, hk, hs⟩
      · exact Or.inl (hsub x h1)
      · exact Or.inr ⟨k, hsub k hk, hs⟩
    · rw [List.mem_singleton] at hx
      subst hx
      rcases keep_fst acc x with h' | ⟨h', _⟩
      · obtain ⟨k, hk, hs⟩ := keep_dropped acc x h'
        exact Or.inr ⟨k, hsub k hk, hs⟩
      · rw [h']; exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))

end SpecTec.Backend.Lean.Backend
