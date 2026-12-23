/-
Port of `spectec/src/backend-lean/render.ml`: `Lean_ast` → PPrint document → text, byte-exact.

Every top-level definition of render.ml has a counterpart of the same name or a NOT PORTED line.

How the file is organised (deviation in ORDER only: Lean needs definitions before their uses)
* OCaml's single `let rec render_command … and …` group is split into (1) the mutual block of the functions that
  recurse through `Term` (`render_term`, `render_argument`, `render_struct_inst_field`, `render__slice_bounds`,
  `render_fun_binder`, `render_bracketed_binder`, `render_tactic_seq`, `render_tactic`, plus the helpers below), then
  (2) the remaining functions (`render_num`, `render_id`, `render_decl_modifier`, … `render_command`, `render__script`),
  in the order of render.ml where possible.
* `render_num`, `render__index_type`, `render_level`, `render_let_opt`, `render_let_config_item`,
  `render_struct_inst_l_val`, `render__ident_or_hole`, `render_id` do not mention `Term`: they come BEFORE the block.
* Helpers with no OCaml counterpart (names end in the OCaml lambda they stand for): `render_arguments`
  (`List.map render_argument (NonEmptyList.to_list args)`), `render_fun_binders` (same for `fun_binder`),
  `render_case` (the lambda of the `Match` branch), `render_let_decl` (the `LetPatDecl` match of the `Let` branch),
  `render_premise` / `render_premise_lines` (`Premises`).
* Termination: well-founded on `sizeOf`, as in `Lean_utils`; every function is pure and total.

The ONE exception (`Premises []`)
OCaml: `Premises lines` calls `Util.Lib.List.split_last lines` = `Option.get` and raises `Invalid_argument "option is None"`
when `lines = []`. The document builders here are total (no monad): `render_premise_lines []` is `[]`, i.e. `Premises []`
renders as an empty indented block. The exception is reproduced by the entry point `render_script_to_string`
(`Result String`): it first checks `has_empty_premises` (a traversal of the whole script, no OCaml counterpart) and
throws `Exn.invalid_argument "option is None"` exactly when OCaml's renderer would have raised (any `Premises []`
anywhere in the script makes the OCaml run raise; which one is irrelevant as the exception carries no position).
Lemmas: `render_premise_lines_snoc` (for non-empty lists the lines are those of the OCaml: `map render_premise ps @ [conclusion]`).

Everything else is as in the OCaml, bug for bug: no escaping
in `Text`/doc comments/`«»`, double spaces in `opaque X  : T`, `intros ;`, `DefCases` without space after `|`, …
(Since the OCaml commit c9516fbc6 "fix S3", the operand of `Not` is always parenthesised, and the left-hand side of a
`FunType` is also parenthesised when it is a `→` application or a `FunType`.)
The hole-free `pretty 1.0 80` is `Doc.pretty` (width/ribbon provably irrelevant, Doc.lean).
`strip_trailing_whitespace_per_line` / `normalize_trailing_newline` (render.ml:681-704) are ported in `Doc.lean`.
-/
import SpecTec.Util.Lib
import SpecTec.Util.Zarith
import SpecTec.Util.Wf
import SpecTec.Util.Error
import SpecTec.Xl.Num
import SpecTec.Backend.Lean.Lean_ast
import SpecTec.Backend.Lean.Doc
import SpecTec.Backend.Lean.Lean_builder

namespace SpecTec.Backend.Lean.Render
open SpecTec.Util.Lib SpecTec.Util.Error SpecTec.Util.Zarith SpecTec.Xl.Num
open SpecTec.Backend.Lean.Lean_ast SpecTec.Backend.Lean.Doc

/-! ## Leaves (no `Term` inside) -/

/-- OCaml `render_num` (render.ml:103-112). `Z.to_string` is `toString`, `%.17g` is `format_g 17`. -/
def render_num (num : _Numtype) : Document :=
  match num with
  | .LeanNat n => string (Z.to_string (Int.ofNat n))
  | .LeanInt i =>
    if i ≥ Z.zero then
      string (Z.to_string i)
    else
      string ("-" ++ Z.to_string (Z.abs i))
  | .LeanRat q => string (Z.to_string q.num ++ "/" ++ Z.to_string (Int.ofNat q.den))
  | .LeanReal r => string (format_g 17 r)

/-- OCaml `render_id` (render.ml:151-156; the `TODO: adapt more properly` list is kept as is). -/
def render_id (a : String) : Document :=
  match a with
  | "rec" => string "rec_"
  | "bool" => string "nat_of_bool"
  | "mut" | "local" | "export" | "import" | "catch" | "syntax" | "at" => string ("«" ++ a ++ "»")
  | _ => string a

/-- OCaml `render_struct_inst_l_val`. -/
def render_struct_inst_l_val (silv : Struct_inst_l_val) : Document :=
  match silv with
  | .Ident_SILV id => render_id id
  | .Num_SILV i => string (toString i)

/-- OCaml `render__index_type`. -/
def render__index_type (index_type : _Index_type) : Document :=
  match index_type with
  | .Plain => string ""
  | .Option => string "?"
  | .Unsafe => string "!"

/-- OCaml `render_level`. -/
def render_level (level : Level) : Document :=
  match level with
  | .LevelLit n => string (toString n)
  | .LevelVar id => render_id id

/-- OCaml `render_let_opt`. -/
def render_let_opt (opt : Let_opt) : Document :=
  match opt with
  | .Nondep => string "nondep"
  | .PostponeValue => string "postponeValue"
  | .UsedOnly => string "usedOnly"
  | .Zeta => string "zeta"
  | .Generalize => string "generalize"

/-- OCaml `render_let_config_item` (note: `LetOptEq`'s name is NOT passed through `render_id`). -/
def render_let_config_item (item : Let_config_item) : Document :=
  match item with
  | .LetOptPos opt => string " +" ^^ render_let_opt opt
  | .LetOptNeg opt => string " -" ^^ render_let_opt opt
  | .LetOptEq id => string " (eq := " ^^ string id ^^ string ")"

/-- OCaml `render__ident_or_hole`. -/
def render__ident_or_hole (ioh : _Ident_or_hole) : Document :=
  match ioh with
  | .Ident_IOH ident => render_id ident
  | .Hole_IOH _ => string "_"

/-- Local helper of `render_term`/`render_bracketed_binder`:
`separate (string " ") (List.map render__ident_or_hole (NonEmptyList.to_list idents))`. -/
def render_ident_or_holes (idents : NonEmptyList.T _Ident_or_hole) : Document :=
  separate (string " ") ((NonEmptyList.to_list idents).map render__ident_or_hole)

/-! ## The terms -/

/-- The local `render_premise` of the `Premises` branch, applied to a premise `p` and its rendering `s = render_term p`
(parenthesise a premise whose outermost operator has lower or equal precedence than `→`, then append `" →"`). -/
def render_premise (p : Term) (s : Document) : Document :=
  let needs_parens := match p with
    | .BoundedForall .. => true
    | .BinaryInfixFunApp _ (.Ident "↔") _ => true
    | .FunType .. => true
    | _ => false
  (if needs_parens then string "(" ^^ s ^^ string ")" else s) ^^ string " →"

mutual

/-- OCaml `render_argument` (render.ml:96-101). -/
def render_argument (arg : Argument) : Document :=
  match arg with
  | .Term t =>
    let atomic := match t with
      | .Ident _ | .Num _ | .Hole _ | .LeadingDot _ | .List _ => true
      | _ => false
    if atomic then render_term t
    else string "(" ^^ render_term t ^^ string ")"
termination_by sizeOf arg

/-- `List.map render_argument (NonEmptyList.to_list args)` (no OCaml counterpart as a function). -/
def render_arguments (args : NonEmptyList.T Argument) : List Document :=
  render_argument args.head :: args.tail.map (fun a => render_argument a)
termination_by sizeOf args
decreasing_by
  all_goals first
    | (cases args; simp_wf; omega)
    | (obtain ⟨h, t⟩ := args; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

/-- OCaml `render_struct_inst_field`. -/
def render_struct_inst_field (sif : Struct_inst_field) : Document :=
  match sif with
  | .Ident_SIF id => render_id id
  | .AssignedField l_val is_private term =>
    let l_val_str := render_struct_inst_l_val l_val
    let privacy_str := if is_private then string "private " else string ""
    let term_str := render_term term
    group (privacy_str ^^ l_val_str ^^ string " := " ^^ term_str)
termination_by sizeOf sif

/-- OCaml `render__slice_bounds`. -/
def render__slice_bounds (bounds : _Slice_bounds) : Document :=
  match bounds with
  | .SliceFrom e => string (toString (0 : Int)) ^^ string " : " ^^ render_term e
  | .SliceTo e => render_term e ^^ string " : _"
  | .SliceBetween e1 e2 => render_term e1 ^^ string " : " ^^ render_term e2
termination_by sizeOf bounds

/-- OCaml `render_fun_binder`. -/
def render_fun_binder (binder : Fun_binder) : Document :=
  match binder with
  | .Ident_FB id => render_id id
  | .BracketedBinder_FB bb => render_bracketed_binder bb
  | .Hole_FB => string "_"
termination_by sizeOf binder

/-- `List.map render_fun_binder (NonEmptyList.to_list params)` (no OCaml counterpart as a function). -/
def render_fun_binders (params : NonEmptyList.T Fun_binder) : List Document :=
  render_fun_binder params.head :: params.tail.map (fun a => render_fun_binder a)
termination_by sizeOf params
decreasing_by
  all_goals first
    | (cases params; simp_wf; omega)
    | (obtain ⟨h, t⟩ := params; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

/-- OCaml `render_bracketed_binder`. -/
def render_bracketed_binder (binder : Bracketed_binder) : Document :=
  match binder with
  | .ExplicitParam idents term =>
    let idents_str := render_ident_or_holes idents
    let term_str := render_term term
    string "(" ^^ idents_str ^^ string " : " ^^ term_str ^^ string ")"
  | .OptAutoParam idents term1 term2 =>
    let idents_str := render_ident_or_holes idents
    let term1_str := render_term term1
    let term2_str := render_term term2
    string "(" ^^ idents_str ^^ string " : " ^^ term1_str ^^ string " := " ^^ term2_str ^^ string ")"
  | .ImplicitParam idents term =>
    let idents_str := render_ident_or_holes idents
    let term_str := render_term term
    string "{" ^^ idents_str ^^ string " : " ^^ term_str ^^ string "}"
  | .InstanceParam term =>
    string "[" ^^ render_term term ^^ string "]"
termination_by sizeOf binder

/-- The lambda of the `Match` branch: `fun (pattern, body) -> "| " ^^ pats ^^ " => " ^^ body`. -/
def render_case (c : List Term × Term) : Document :=
  let pattern_str := separate (string ", ") (c.1.map (fun p => render_term p))
  let body_str := render_term c.2
  string "| " ^^ pattern_str ^^ string " => " ^^ body_str
termination_by sizeOf c
decreasing_by
  all_goals first
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt c; omega)
    | (have := SpecTec.Util.Wf.sizeOf_fst_lt c; have := List.sizeOf_lt_of_mem ‹_ ∈ c.1›; omega)

/-- The `LetPatDecl` match of the `Let` branch: `" " pat (" : " type)? " :=" " " value`. -/
def render_let_decl (let_decl : Let_decl) : Document :=
  match let_decl with
  | .LetPatDecl ⟨pat, type_, value⟩ =>
    space ^^ render_term pat
    ^^ (match type_ with
        | some t => string " : " ^^ render_term t
        | none => empty)
    ^^ string " :=" ^^ space ^^ render_term value
termination_by sizeOf let_decl

/-- `List.map render_premise premises @ [render_term conclusion]` where `(premises, conclusion) = split_last lines`,
for a NON-EMPTY `lines` (see the file header for `[]`; lemma `render_premise_lines_snoc`). -/
def render_premise_lines (lines : List Term) : List Document :=
  match lines with
  | [] => []
  | [c] => [render_term c]
  | p :: rest => render_premise p (render_term p) :: render_premise_lines rest
termination_by sizeOf lines

/-- OCaml `render_term` (render.ml:158-414). -/
def render_term (term : Term) : Document :=
  match term with
  | .Hole _ => string "_"

  | .FunType t1 t2 =>
      -- ↔ has precedence 20 in Lean 4, lower than → at 25: without parentheses `A ↔ B → C` parses as
      -- `A ↔ (B → C)`. → is right-associative, so `(A → B) → C` needs them too. ∀ extends to the right, so
      -- `∀ x ∈ S, P → Q` parses as `∀ x ∈ S, (P → Q)`.
      -- (the OCaml matches `t1` and renders it in the branch; the test is made first so that `t1` is not refined)
      let paren := match t1 with
        | .BinaryInfixFunApp _ (.Ident "↔") _
        | .BinaryInfixFunApp _ (.Ident "→") _
        | .FunType ..
        | .BoundedForall .. => true
        | _ => false
      let t1_str := if paren then string "(" ^^ render_term t1 ^^ string ")" else render_term t1
      let t2_str := render_term t2
      t1_str ^^ string " → " ^^ t2_str

  | .Ident id => render_id id

  | .Sort_ level => (string "Sort ") ^^ (render_level level)

  | .Type_ none => string "Type"

  | .Type_ (some level) => (string "Type ") ^^ (render_level level)

  | .Prop_ => string "Prop"

  | .ProdType t1 t2 => (render_term t1) ^^ string " × " ^^ (render_term t2)

  | .FunApp t1 args =>
      let args_str := separate (string " ") (render_arguments args)
      (render_term t1) ^^ string " " ^^ args_str

  | .FunAppEllipsis t1 args =>
      let args_str := separate (string " ") (args.map (fun a => render_argument a))
      (render_term t1) ^^ string " " ^^ args_str ^^ string " ..."

  | .Num num => render_num num

  | .Text s => string "\"" ^^ string s ^^ string "\""

  | .BinaryInfixFunApp arg1 term arg2 =>
      let arg1_str := render_argument arg1
      let term_str := render_term term
      let arg2_str := render_argument arg2
      arg1_str ^^ string " " ^^ term_str ^^ string " " ^^ arg2_str

  | .Tuple terms =>
      let terms_str := separate (string ", ") (terms.map (fun t => render_term t))
      string "(" ^^ terms_str ^^ string ")"

  | .DotProj t1 t2 =>
      let atomic := match t1 with
        | .Ident _ | .DotProj .. | .Tuple _ | .Num _ | .Text _ => true
        | _ => false
      let t1_str := if atomic then render_term t1 else string "(" ^^ render_term t1 ^^ string ")"
      let t2_str := render_term t2
      t1_str ^^ string "." ^^ t2_str

  | .LeadingDot t =>
      let t_str := render_term t
      string "." ^^ t_str

  | .Struct fields type_annotation =>
      let fields := fields.map (fun f => render_struct_inst_field f)
      let fields_str := separate hardline fields
      let type_annotation_str := match type_annotation with
        | none => empty
        | some t => string " : " ^^ render_term t
      string "{"
      ^^ nest 2 (hardline ^^ fields_str ^^ type_annotation_str)
      ^^ hardline
      ^^ string "}"

  | .List terms =>
      let terms_str := separate (string ", ") (terms.map (fun t => render_term t))
      string "["
      ^^ terms_str
      ^^ string "]"

  | .Index collection index index_type =>
      let collection_str := string "(" ^^ render_term collection ^^ string ")"
      let index_str := render_term index
      let index_type_str := render__index_type index_type
      collection_str
      ^^ string "["
      ^^ index_str
      ^^ string "]"
      ^^ index_type_str

  | .Slice collection bounds =>
      let collection_str := render_term collection
      let bounds_str := render__slice_bounds bounds
      string "["
      ^^ collection_str
      ^^ string "["
      ^^ bounds_str
      ^^ string "]"
      ^^ string "]"

  | .UpdateStruct struct_to_update fields_to_update =>
      let struct_to_update_str := render_term struct_to_update
      let struct_inst_field_strs := fields_to_update.map (fun f => render_struct_inst_field f)
      let fields_to_update_str := separate hardline struct_inst_field_strs
      string "{"
      ^^ nest 2 (hardline ^^ struct_to_update_str ^^ string " with " ^^ hardline ^^ fields_to_update_str)
      ^^ hardline
      ^^ string "}"

  | .Lambda params body =>
      let params_str := separate (string " ") (render_fun_binders params)
      let body_str := render_term body
      string "fun "
      ^^ params_str
      ^^ string " => "
      ^^ body_str

  | .IfThenElse cond then_branch else_branch =>
      let cond_str := render_term cond
      let then_branch_str := render_term then_branch
      let else_branch_str := render_term else_branch
      string "if "
      ^^ nest 2 (hardline ^^ cond_str)
      ^^ hardline ^^ string "then"
      ^^ nest 2 (hardline ^^ then_branch_str)
      ^^ hardline ^^ string "else"
      ^^ nest 2 (hardline ^^ else_branch_str)

  | .Match match_terms cases =>
      let match_terms_str := separate (string ", ") (match_terms.map (fun t => render_term t))
      let cases_strs := cases.map (fun c => render_case c)
      let cases_str := separate hardline cases_strs
      string "match "
      ^^ match_terms_str
      ^^ string " with"
      ^^ hardline
      ^^ cases_str

  | .By tactic_seq =>
      let tactic_seq_str := render_tactic_seq tactic_seq
      string "by "
      ^^ nest 2 (hardline ^^ tactic_seq_str)

  | .RightPipelineField term1 term2 =>
      let term1_str := render_term term1
      let term2_str := render_term term2
      term1_str
      ^^ string " |>."
      ^^ term2_str

  | .AnonymousApp =>
      string "(· ·)"

  | .BoundedForall var collection body =>
      -- ∀ var ∈ collection, body
      string "∀ "
      ^^ render_id var
      ^^ string " ∈ "
      ^^ render_term collection
      ^^ string ", "
      ^^ render_term body

  | .Not term =>
      string "¬ "
      ^^ string "(" ^^ render_term term ^^ string ")"

  | .Premises lines_terms =>
      -- Each premise on its own line followed by →, then the conclusion (the last element).
      nest 2 (hardline ^^ separate hardline (render_premise_lines lines_terms))

  | .Let let_config let_decl body =>
      let config_doc :=
        (let_config.map render_let_config_item).foldl cat empty
      let decl_doc := render_let_decl let_decl
      string "let" ^^ config_doc ^^ decl_doc ^^ hardline ^^ render_term body

  | .Sorry => string "sorry"
termination_by sizeOf term

/-- OCaml `render_tactic_seq`. -/
def render_tactic_seq (tactic_seq : List Tactic) : Document :=
  let tactic_strs := tactic_seq.map (fun t => render_tactic t)
  separate (string "; ") tactic_strs
termination_by sizeOf tactic_seq

/-- OCaml `render_tactic`. -/
def render_tactic (tactic : Tactic) : Document :=
  match tactic with
  | .TacticExact term =>
      let term_str := render_term term
      string "exact " ^^ term_str
  | .TacticIntros idents =>
      let idents_str := separate (string " ") (idents.map render_id)
      string "intros " ^^ idents_str
  | .TacticAssumption =>
      string "assumption"
  | .TacticFirst tactic_seqs =>
      let tactic_seq_strs := tactic_seqs.map (fun s => render_tactic_seq s)
      let tactic_seq_str := tactic_seq_strs.map (fun s => string " | " ^^ s ^^ hardline)
      string "first" ^^ nest 2 (hardline ^^ separate empty tactic_seq_str)
termination_by sizeOf tactic

end

/-! ## Declarations and commands -/

/-- OCaml `render_params`. -/
def render_params (param : _Params) : Document :=
  match param with
  | .Ident_P ident => render_id ident
  | .Hole_P _ => string "_"
  | .BracketedBinder binder => render_bracketed_binder binder

/-- OCaml `render_decl_sig` (NO leading space: callers add one, so an empty parameter list gives a double space). -/
def render_decl_sig (s : Decl_sig) : Document :=
  let (params, term) := s
  let params_str := separate (string " ") (params.map render_params)
  let term_str := render_term term
  params_str ^^ string " : " ^^ term_str

/-- OCaml `render_opt_decl_sig`. -/
def render_opt_decl_sig (opt_decl_sig : Opt_decl_sig) : Document :=
  match opt_decl_sig with
  | ([], some term) =>
    string " : " ^^ render_term term
  | (params, some term) =>
    let params_str := separate space (params.map render_params)
    space ^^ params_str ^^ string " : " ^^ render_term term
  | ([], none) =>
    empty
  | (params, none) =>
    space ^^ separate space (params.map render_params)

/-- OCaml `render_decl_modifier` (the comment sits on its own line; flags are space-separated, then a space). -/
def render_decl_modifier (modifier : Decl_modifier) : Document :=
  let comment_doc := match modifier.comment with
    | some c => string "/- " ^^ string c ^^ string " -/" ^^ hardline
    | none => empty
  let flag_parts : List Document := [
    (match modifier.visibility with
      | some .Private => some (string "private")
      | some .Protected => some (string "protected")
      | some .Public => some (string "public")
      | none => none),
    (if modifier.noncomputable_ then some (string "noncomputable") else none),
    (if modifier.unsafe_ then some (string "unsafe") else none),
    (match modifier.recursion_modifer with
      | some .Partial => some (string "partial")
      | some .NonRec => some (string "nonrec")
      | none => none)
  ].filterMap id
  let flags_doc := match flag_parts with
    | [] => empty
    | _ => separate space flag_parts ^^ space
  comment_doc ^^ flags_doc

/-- OCaml `render__def_case` (no space after `|`). -/
def render__def_case (case : _Def_case) : Document :=
  let (pattern, body) := case
  let pattern_str := render_term pattern
  let body_str := render_term body
  string "|"
  ^^ pattern_str
  ^^ string " => "
  ^^ body_str

/-- OCaml `render__def`. -/
def render__def (def_ : _Def) : Document :=
  match def_ with
  | .DefAsgn modifier id signature body =>
    let modifier_str := render_decl_modifier modifier
    let id_str := render_id id
    let decl_sig_str := render_opt_decl_sig signature
    let term_str := render_term body
    modifier_str
    ^^ string "def "
    ^^ id_str
    ^^ decl_sig_str
    ^^ string " :="
    ^^ nest 2 (hardline ^^ term_str)
  | .DefCases modifier id signature body =>
    let modifier_str := render_decl_modifier modifier
    let id_str := render_id id
    let decl_sig_str := render_opt_decl_sig signature
    let cases_str := separate hardline (body.map render__def_case)
    modifier_str
    ^^ string "def "
    ^^ id_str
    ^^ decl_sig_str
    ^^ nest 2 (hardline ^^ cases_str)
  | .DefStruct modifier id signature body =>
    let modifier_str := render_decl_modifier modifier
    let id_str := render_id id
    let decl_sig_str := render_opt_decl_sig signature
    let fields_str := separate hardline (body.map render_struct_inst_field)
    modifier_str
    ^^ string "def "
    ^^ id_str
    ^^ decl_sig_str
    ^^ string " where"
    ^^ nest 2 (hardline ^^ fields_str)

/-- OCaml `render__deriving` (the class names are NOT passed through `render_id`). -/
def render__deriving (deriving_ : _Deriving) : Document :=
  match deriving_.deriving_ with
  | [] => empty
  | idents => string ("deriving ") ^^ (separate (string ", ") (idents.map string))

/-- OCaml `render__inductive_case`. -/
def render__inductive_case (case : _Inductive_case) : Document :=
  let modifier_str := render_decl_modifier case.modifier
  let id_str := render_id case.id
  let decl_sig_str := render_opt_decl_sig case.signature
  string "| "
  ^^ modifier_str
  ^^ id_str
  ^^ decl_sig_str

/-- OCaml `render__inductive`. -/
def render__inductive (ind : _Inductive) : Document :=
  let modifier_str := render_decl_modifier ind.modifier
  let id_str := render_id ind.id
  let decl_sig_str := render_opt_decl_sig ind.signature
  let cases_str := separate hardline (ind.cases.map render__inductive_case)
  let deriving_str := render__deriving ind.deriving_
  modifier_str
  ^^ string "inductive "
  ^^ id_str
  ^^ decl_sig_str
  ^^ string " where"
  ^^ nest 2 (hardline ^^ cases_str)
  ^^ hardline
  ^^ deriving_str

/-- OCaml `render__abbrev` (`AbbrevCases`: no separator before the first case, as in the OCaml). -/
def render__abbrev (ab : _Abbrev) : Document :=
  match ab with
  | .AbbrevAsgn modifier id signature body =>
    let modifier_str := render_decl_modifier modifier
    let id_str := render_id id
    let decl_sig_str := render_opt_decl_sig signature
    let term_str := render_term body
    modifier_str
    ^^ string "abbrev "
    ^^ id_str
    ^^ decl_sig_str
    ^^ string " := "
    ^^ term_str
  | .AbbrevCases modifier id signature body =>
    let modifier_str := render_decl_modifier modifier
    let id_str := render_id id
    let decl_sig_str := render_opt_decl_sig signature
    let cases_str := separate hardline (body.map render__def_case)
    modifier_str
    ^^ string "abbrev "
    ^^ id_str
    ^^ decl_sig_str
    ^^ cases_str

/-- OCaml `render_struct_field`. -/
def render_struct_field (sf : Struct_field) : Document :=
  match sf with
  | .StructSimpleBinder modifier id signature =>
      (render_decl_modifier modifier)
      ^^ (render_id id)
      ^^ (render_opt_decl_sig signature)

/-- OCaml `render__structure`. -/
def render__structure (s : _Structure) : Document :=
  let modifier_str := render_decl_modifier s.modifier
  let id_str := render_id s.id
  let binders := separate (string " ") (s.binders.map render_bracketed_binder)
  let universe_str := match s.universe_ with
    | none => empty
    | some r => render_term r
  let constructor := match s.constructor with
    | none => none
    | some (constructor_modifier, constructor_id) =>
        some ((render_decl_modifier constructor_modifier) ^^ (render_id constructor_id) ^^ string " ::")
  let fields_str := separate hardline (s.fields.map render_struct_field)
  let deriving_str := render__deriving s.deriving_
  modifier_str
  ^^ string "structure "
  ^^ id_str
  ^^ binders
  ^^ universe_str
  ^^ string " where"
  ^^ nest 2 (
    (match constructor with | none => empty | some c => hardline ^^ c)
    ^^ hardline ^^ fields_str
  )
  ^^ hardline
  ^^ deriving_str

/-- OCaml `render__derive_deceq`. -/
def render__derive_deceq (d : _Derive_deceq) : Document :=
  string "derive_deceq "
  ^^ separate (string " ") ((NonEmptyList.to_list d).map render_id)

/-- OCaml `render_axiom`. -/
def render_axiom (ax : Axiom) : Document :=
  let id_str := render_id ax.id
  let decl_sig_str := render_decl_sig ax.signature
  string "axiom "
  ^^ id_str
  ^^ space
  ^^ decl_sig_str

/-- OCaml `render_theorem`. -/
def render_theorem (theorem_ : _Theorem) : Document :=
  let modifier_str := render_decl_modifier theorem_.modifier
  let id_str := render_id theorem_.id
  let decl_sig_str := render_decl_sig theorem_.signature
  let proof_str := render_term theorem_.proof
  modifier_str
  ^^ string "theorem "
  ^^ id_str
  ^^ space
  ^^ decl_sig_str
  ^^ string " :="
  ^^ nest 2 (hardline ^^ proof_str)

/-- OCaml `render_instance`. -/
def render_instance (inst : Instance) : Document :=
  let modifier_str := render_decl_modifier inst.modifier
  let priority_str := match inst.priority with
    | none => empty
    | some p => string " (priority := " ^^ string (toString p) ^^ string ")"
  let id_str := match inst.id with
    | none => empty
    | some id => render_id id ^^ string " "
  let decl_sig_str := render_decl_sig inst.signature
  let body_strs := inst.body.map render_struct_inst_field
  let body_str := separate hardline body_strs
  modifier_str
  ^^ string "instance "
  ^^ priority_str
  ^^ id_str
  ^^ decl_sig_str
  ^^ string " where"
  ^^ nest 2 (hardline ^^ body_str)

/-- OCaml `render_mutual`. -/
def render_mutual (mutual_ : Mutual) : Document :=
  match mutual_ with
  | .MutualInductiveStructure inds structs =>
    let inds_str := separate hardline (inds.map render__inductive)
    let structs_str := separate hardline (structs.map render__structure)
    group (string "mutual" ^^ hardline ^^ inds_str ^^ hardline ^^ structs_str ^^ hardline ^^ string "end")
  | .MutualDefAbbrev defs abbrevs =>
    let defs_str := separate hardline (defs.map render__def)
    let abbrevs_str := separate hardline (abbrevs.map render__abbrev)
    group (string "mutual" ^^ hardline ^^ defs_str ^^ hardline ^^ abbrevs_str ^^ hardline ^^ string "end")

/-- OCaml `render_opaque` (note the double space for an empty parameter list). -/
def render_opaque (op : Opaque) : Document :=
  let modifier_str := render_decl_modifier op.modifier
  let id_str := render_id op.id
  let decl_sig_str := render_decl_sig op.signature
  let rhs_str := match op.rhs with
    | none => string ""
    | some r => (string ":= ") ^^ (render_term r)
  group (modifier_str ^^ string "opaque " ^^ id_str ^^ string " " ^^ decl_sig_str ^^ string " " ^^ rhs_str)

/-- OCaml `render_command`. -/
def render_command (cmd : Command) : Document :=
  match cmd with
  | .Def def_ => render__def def_
  | .Inductive ind => render__inductive ind
  | .Abbrev ab => render__abbrev ab
  | .Structure s => render__structure s
  | .Opaque o => render_opaque o
  | .Mutual m => render_mutual m
  | .Instance i => render_instance i
  | .Theorem t => render_theorem t
  | .DeriveDeceq d => render__derive_deceq d
  | .Axiom a => render_axiom a

/-- OCaml `render__imports`. -/
def render__imports (imports : _Imports) : Document :=
  separate hardline (imports.map (fun m => string "import " ^^ string m))

/-- OCaml `render__script`. -/
def render__script (script : _Script) : Document :=
  let commands_str := separate (hardline ^^ hardline) (script.commands.map render_command)
  match script.imports with
  | [] => commands_str
  | _ => render__imports script.imports ^^ hardline ^^ hardline ^^ commands_str

-- OCaml `strip_trailing_whitespace_per_line` and `normalize_trailing_newline` (render.ml:681-704): PORTED in `Doc.lean`
-- (`Doc.strip_trailing_whitespace_per_line`, `Doc.normalize_trailing_newline`), together with `Doc.finalize`.

/-! ## `Premises []` (the one exception of the OCaml renderer) -/

mutual
/-- `term_has_empty_premises t`: some sub-term of `t` (any position: arguments, binders, fields, tactics, patterns)
is `Premises []`, i.e. exactly when `render_term t` raises in OCaml (no OCaml counterpart). -/
def term_has_empty_premises (t : Term) : Bool :=
  match t with
  | .Premises [] => true
  | .Premises lines => lines.any (fun l => term_has_empty_premises l)
  | .Hole _ | .Ident _ | .Sort_ _ | .Type_ _ | .Prop_ | .Num _ | .Text _ | .AnonymousApp | .Sorry => false
  | .FunType a b => term_has_empty_premises a || term_has_empty_premises b
  | .ProdType a b => term_has_empty_premises a || term_has_empty_premises b
  | .FunApp f args => term_has_empty_premises f || arguments_have_empty_premises args
  | .FunAppEllipsis f args => term_has_empty_premises f || args.any (fun a => argument_has_empty_premises a)
  | .BinaryInfixFunApp a1 op a2 =>
      argument_has_empty_premises a1 || term_has_empty_premises op || argument_has_empty_premises a2
  | .Tuple ts => ts.any (fun l => term_has_empty_premises l)
  | .DotProj a b => term_has_empty_premises a || term_has_empty_premises b
  | .LeadingDot a => term_has_empty_premises a
  | .Struct fields ann =>
      fields.any (fun f => sif_has_empty_premises f) ||
      (match ann with | none => false | some a => term_has_empty_premises a)
  | .List ts => ts.any (fun l => term_has_empty_premises l)
  | .Index c i _ => term_has_empty_premises c || term_has_empty_premises i
  | .Slice c b => term_has_empty_premises c || bounds_have_empty_premises b
  | .UpdateStruct s fs => term_has_empty_premises s || fs.any (fun f => sif_has_empty_premises f)
  | .Lambda ps body => fun_binders_have_empty_premises ps || term_has_empty_premises body
  | .IfThenElse c t e => term_has_empty_premises c || term_has_empty_premises t || term_has_empty_premises e
  | .Match ts cases =>
      ts.any (fun l => term_has_empty_premises l) || cases.any (fun c => case_has_empty_premises c)
  | .By tacs => tactics_have_empty_premises tacs
  | .RightPipelineField a b => term_has_empty_premises a || term_has_empty_premises b
  | .BoundedForall _ c b => term_has_empty_premises c || term_has_empty_premises b
  | .Not a => term_has_empty_premises a
  | .Let _ d body => let_decl_has_empty_premises d || term_has_empty_premises body
termination_by sizeOf t

def argument_has_empty_premises (a : Argument) : Bool :=
  match a with
  | .Term t => term_has_empty_premises t
termination_by sizeOf a

def arguments_have_empty_premises (args : NonEmptyList.T Argument) : Bool :=
  argument_has_empty_premises args.head || args.tail.any (fun a => argument_has_empty_premises a)
termination_by sizeOf args
decreasing_by
  all_goals first
    | (cases args; simp_wf; omega)
    | (obtain ⟨h, t⟩ := args; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

def sif_has_empty_premises (f : Struct_inst_field) : Bool :=
  match f with
  | .Ident_SIF _ => false
  | .AssignedField _ _ term => term_has_empty_premises term
termination_by sizeOf f

def bounds_have_empty_premises (b : _Slice_bounds) : Bool :=
  match b with
  | .SliceFrom e => term_has_empty_premises e
  | .SliceTo e => term_has_empty_premises e
  | .SliceBetween e1 e2 => term_has_empty_premises e1 || term_has_empty_premises e2
termination_by sizeOf b

def fun_binder_has_empty_premises (b : Fun_binder) : Bool :=
  match b with
  | .Ident_FB _ => false
  | .BracketedBinder_FB bb => bracketed_binder_has_empty_premises bb
  | .Hole_FB => false
termination_by sizeOf b

def fun_binders_have_empty_premises (ps : NonEmptyList.T Fun_binder) : Bool :=
  fun_binder_has_empty_premises ps.head || ps.tail.any (fun a => fun_binder_has_empty_premises a)
termination_by sizeOf ps
decreasing_by
  all_goals first
    | (cases ps; simp_wf; omega)
    | (obtain ⟨h, t⟩ := ps; have := List.sizeOf_lt_of_mem ‹_ ∈ _›; simp at *; omega)

def bracketed_binder_has_empty_premises (b : Bracketed_binder) : Bool :=
  match b with
  | .ExplicitParam _ t => term_has_empty_premises t
  | .OptAutoParam _ t1 t2 => term_has_empty_premises t1 || term_has_empty_premises t2
  | .ImplicitParam _ t => term_has_empty_premises t
  | .InstanceParam t => term_has_empty_premises t
termination_by sizeOf b

def case_has_empty_premises (c : List Term × Term) : Bool :=
  c.1.any (fun p => term_has_empty_premises p) || term_has_empty_premises c.2
termination_by sizeOf c
decreasing_by
  all_goals first
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt c; omega)
    | (have := SpecTec.Util.Wf.sizeOf_fst_lt c; have := List.sizeOf_lt_of_mem ‹_ ∈ c.1›; omega)

def let_decl_has_empty_premises (d : Let_decl) : Bool :=
  match d with
  | .LetPatDecl ⟨pat, type_, value⟩ =>
    term_has_empty_premises pat ||
    (match type_ with | none => false | some t => term_has_empty_premises t) ||
    term_has_empty_premises value
termination_by sizeOf d

def tactic_has_empty_premises (t : Tactic) : Bool :=
  match t with
  | .TacticExact term => term_has_empty_premises term
  | .TacticIntros _ => false
  | .TacticAssumption => false
  | .TacticFirst seqs => seqs.any (fun s => tactics_have_empty_premises s)
termination_by sizeOf t

def tactics_have_empty_premises (ts : List Tactic) : Bool :=
  ts.any (fun t => tactic_has_empty_premises t)
termination_by sizeOf ts
end

def params_have_empty_premises : _Params → Bool
  | .BracketedBinder b => bracketed_binder_has_empty_premises b
  | _ => false

def opt_decl_sig_has_empty_premises (s : Opt_decl_sig) : Bool :=
  s.1.any params_have_empty_premises || (match s.2 with | none => false | some t => term_has_empty_premises t)

def decl_sig_has_empty_premises (s : Decl_sig) : Bool :=
  s.1.any params_have_empty_premises || term_has_empty_premises s.2

def def_has_empty_premises : _Def → Bool
  | .DefAsgn _ _ s b => opt_decl_sig_has_empty_premises s || term_has_empty_premises b
  | .DefCases _ _ s cs =>
    opt_decl_sig_has_empty_premises s || cs.any (fun c => term_has_empty_premises c.1 || term_has_empty_premises c.2)
  | .DefStruct _ _ s fs => opt_decl_sig_has_empty_premises s || fs.any sif_has_empty_premises

def abbrev_has_empty_premises : _Abbrev → Bool
  | .AbbrevAsgn _ _ s b => opt_decl_sig_has_empty_premises s || term_has_empty_premises b
  | .AbbrevCases _ _ s cs =>
    opt_decl_sig_has_empty_premises s || cs.any (fun c => term_has_empty_premises c.1 || term_has_empty_premises c.2)

def inductive_has_empty_premises (i : _Inductive) : Bool :=
  opt_decl_sig_has_empty_premises i.signature || i.cases.any (fun c => opt_decl_sig_has_empty_premises c.signature)

def structure_has_empty_premises (s : _Structure) : Bool :=
  s.binders.any bracketed_binder_has_empty_premises ||
  (match s.universe_ with | none => false | some t => term_has_empty_premises t) ||
  s.fields.any (fun f => match f with | .StructSimpleBinder _ _ sg => opt_decl_sig_has_empty_premises sg)

/-- Some `Term` of the command is (or contains) `Premises []`. -/
def command_has_empty_premises : Command → Bool
  | .Def d => def_has_empty_premises d
  | .Inductive i => inductive_has_empty_premises i
  | .Abbrev a => abbrev_has_empty_premises a
  | .Structure s => structure_has_empty_premises s
  | .Opaque o => decl_sig_has_empty_premises o.signature ||
      (match o.rhs with | none => false | some t => term_has_empty_premises t)
  | .Mutual (.MutualInductiveStructure inds structs) =>
      inds.any inductive_has_empty_premises || structs.any structure_has_empty_premises
  | .Mutual (.MutualDefAbbrev defs abbrevs) =>
      defs.any def_has_empty_premises || abbrevs.any abbrev_has_empty_premises
  | .Instance i => decl_sig_has_empty_premises i.signature || i.body.any sif_has_empty_premises
  | .Theorem t => decl_sig_has_empty_premises t.signature || term_has_empty_premises t.proof
  | .DeriveDeceq _ => false
  | .Axiom a => decl_sig_has_empty_premises a.signature

def has_empty_premises (script : _Script) : Bool :=
  script.commands.any command_has_empty_premises

/-! ## Entry point -/

/-- OCaml `render_script_to_string` (render.ml:706-711):
`PPrint.ToBuffer.pretty 1.0 80 buf (render__script script)` then `strip_trailing_whitespace_per_line` then
`normalize_trailing_newline` (= `Doc.finalize`). Raises `Invalid_argument "option is None"` iff the script contains
a `Premises []` (see the file header). -/
def render_script_to_string (script : _Script) : Result String :=
  if has_empty_premises script then invalid_arg "option is None"
  else pure (finalize (render__script script))

/-- The total part of `render_script_to_string`, for scripts without `Premises []`. -/
def render_script_to_string' (script : _Script) : String := finalize (render__script script)


/-! ## Sanity lemmas (no OCaml counterpart) -/

/-- The seven escaped keywords are always quoted (`render_id` never returns one bare). -/
theorem render_id_keywords :
    render_id "mut" = string "«mut»" ∧ render_id "local" = string "«local»" ∧ render_id "export" = string "«export»" ∧
    render_id "import" = string "«import»" ∧ render_id "catch" = string "«catch»" ∧
    render_id "syntax" = string "«syntax»" ∧ render_id "at" = string "«at»" := by
  decide

/-- The two renamings, and the (OCaml-faithful) collision: `rec` and `rec_`, `bool` and `nat_of_bool` render alike. -/
theorem render_id_renames :
    render_id "rec" = render_id "rec_" ∧ render_id "bool" = render_id "nat_of_bool" := by
  decide

/-- Every other identifier is rendered verbatim, when it is not one of the special names. -/
theorem render_id_other (a : String)
    (h1 : a ≠ "rec") (h2 : a ≠ "bool") (h3 : a ≠ "mut") (h4 : a ≠ "local") (h5 : a ≠ "export")
    (h6 : a ≠ "import") (h7 : a ≠ "catch") (h8 : a ≠ "syntax") (h9 : a ≠ "at") :
    render_id a = string a := by
  unfold render_id
  split <;> simp_all

/-- `render_id` is the identity on names that need no escaping, as far as the rendered text goes. -/
theorem render_render_id_other (a : String) (i : Nat)
    (h1 : a ≠ "rec") (h2 : a ≠ "bool") (h3 : a ≠ "mut") (h4 : a ≠ "local") (h5 : a ≠ "export")
    (h6 : a ≠ "import") (h7 : a ≠ "catch") (h8 : a ≠ "syntax") (h9 : a ≠ "at") :
    render (render_id a) i = a := by
  rw [render_id_other a h1 h2 h3 h4 h5 h6 h7 h8 h9, render_string]

/-- For a negative integer the OCaml's `"-" ^ Z.to_string (Z.abs i)` is `Z.to_string i`. -/
theorem neg_to_string (i : Int) (h : ¬ i ≥ Z.zero) : "-" ++ Z.to_string (Z.abs i) = Z.to_string i := by
  cases i with
  | ofNat n => exact absurd (by simp [Z.zero]) h
  | negSucc m => simp [Z.to_string, Z.abs, Int.repr]; rfl

/-- `LeanInt` negative branch is `Z.to_string` (the branch of the OCaml is redundant). -/
theorem render_num_leanInt (i : Int) : render_num (.LeanInt i) = string (Z.to_string i) := by
  by_cases h : i ≥ Z.zero
  · simp [render_num, h]
  · simp [render_num, h, neg_to_string i h]

/-- `Premises` is the only constructor whose rendering of an identifier-free argument list is a block of lines;
for a non-empty list the lines are exactly those of the OCaml (`map render_premise premises @ [conclusion]`). -/
theorem render_premise_lines_snoc (ps : List Term) (c : Term) :
    render_premise_lines (ps ++ [c]) = ps.map (fun p => render_premise p (render_term p)) ++ [render_term c] := by
  induction ps with
  | nil => simp [render_premise_lines]
  | cons p rest ih =>
    cases rest with
    | nil => simp [render_premise_lines]
    | cons q qs =>
      simp only [List.cons_append, render_premise_lines] at ih ⊢
      rw [ih]
      simp

/-- One line per premise plus the conclusion. -/
theorem render_premise_lines_length (lines : List Term) : (render_premise_lines lines).length = lines.length := by
  induction lines with
  | nil => simp [render_premise_lines]
  | cons p rest ih =>
    cases rest with
    | nil => simp [render_premise_lines]
    | cons q qs => simp only [render_premise_lines, List.length_cons] at ih ⊢; rw [ih]

/-- `Premises []` renders as an empty indented block (the OCaml raises: see `render_script_to_string_error`). -/
theorem render_premise_lines_nil : render_premise_lines [] = [] := by
  simp [render_premise_lines]

/-- A plain identifier argument is not parenthesised. -/
theorem render_argument_ident (x : Ident) : render_argument (.Term (.Ident x)) = render_id x := by
  simp [render_argument, render_term]

/-- The operand of `Not` is always parenthesised (since the OCaml commit c9516fbc6; before, it never was). -/
theorem render_not (t : Term) (i : Nat) :
    render (render_term (.Not t)) i = "¬ " ++ "(" ++ render (render_term t) i ++ ")" := by
  rw [render_term]
  simp only [render_cat, render_string, String.append_assoc]

/-- `Sorry` renders as `sorry`. -/
theorem render_sorry (i : Nat) : render (render_term .Sorry) i = "sorry" := by
  rw [render_term]
  simp [render_string]

/-- `Text` is not escaped. -/
theorem render_text_noescape (s : String) (i : Nat) :
    render (render_term (.Text s)) i = "\"" ++ s ++ "\"" := by
  rw [render_term]
  simp [render_cat, render_string, String.append_assoc]

/-- A `Tuple` is parenthesised and comma-separated; the empty tuple is `()`. -/
theorem render_tuple_nil (i : Nat) : render (render_term (.Tuple [])) i = "()" := by
  rw [render_term]
  simp [render_cat, render_string, separate_nil, render_empty]

/-- A `List` of one element is `[x]` (no space, no parentheses). -/
theorem render_list_singleton (t : Term) (i : Nat) :
    render (render_term (.List [t])) i = "[" ++ render (render_term t) i ++ "]" := by
  rw [render_term]
  simp [render_cat, render_string, separate_singleton, String.append_assoc]

/-- `AnonymousApp` is `(· ·)`. -/
theorem render_anonymousApp (i : Nat) : render (render_term .AnonymousApp) i = "(· ·)" := by
  rw [render_term]; simp [render_string]

/-- Without a `Premises []` anywhere, `render_script_to_string` succeeds with the finalized document. -/
theorem render_script_to_string_ok (script : _Script) (h : has_empty_premises script = false) :
    render_script_to_string script = .ok (finalize (render__script script)) := by
  simp [render_script_to_string, h]; rfl

/-- With a `Premises []`, it raises `Invalid_argument "option is None"` (the exception of `Util.Lib.List.split_last`). -/
theorem render_script_to_string_error (script : _Script) (h : has_empty_premises script = true) :
    render_script_to_string script = .error (.invalid_argument "option is None") := by
  simp [render_script_to_string, h, invalid_arg, throw, throwThe, MonadExceptOf.throw]

/-- An empty script is the text `"\n"` (also the empty-document case of `normalize_trailing_newline`). -/
theorem render_script_to_string_empty : render_script_to_string ⟨[], []⟩ = .ok "\n" := by
  rw [render_script_to_string_ok _ rfl]
  exact congrArg Except.ok finalize_empty

/-- Whatever the script, a successful rendering ends in exactly the newline added by `normalize_trailing_newline`. -/
theorem render_script_to_string_getLast (script : _Script) (r : String)
    (h : render_script_to_string script = .ok r) : r.toList.getLast? = some '\n' := by
  unfold render_script_to_string at h
  split at h
  · simp [invalid_arg, throw, throwThe, MonadExceptOf.throw] at h
  · simp [pure, Except.pure] at h
    subst h
    exact finalize_getLast _

/-- `render_script_to_string` is idempotent on the post-processing: a second `normalize_trailing_newline` changes nothing. -/
theorem render_script_to_string_normalized (script : _Script) (r : String)
    (h : render_script_to_string script = .ok r) : normalize_trailing_newline r = r := by
  unfold render_script_to_string at h
  split at h
  · simp [invalid_arg, throw, throwThe, MonadExceptOf.throw] at h
  · simp [pure, Except.pure] at h
    subst h
    exact finalize_idem_normalize _

/-- The empty script has no empty premises; neither has any list of commands that is empty. -/
theorem has_empty_premises_nil (imports : _Imports) : has_empty_premises ⟨imports, []⟩ = false := rfl

/-- `Premises []` is detected at top level of a term. -/
theorem term_has_empty_premises_nil : term_has_empty_premises (.Premises []) = true := by
  rw [term_has_empty_premises]

/-- A tuple in argument position gets a second pair of parentheses (`f ((a, b))`). -/
theorem render_argument_tuple (ts : List Term) (i : Nat) :
    render (render_argument (.Term (.Tuple ts))) i = "(" ++ render (render_term (.Tuple ts)) i ++ ")" := by
  rw [render_argument]
  simp [render_cat, render_string, String.append_assoc]
  all_goals (intros; contradiction)

/-- A `Premises []` nested as the conclusion of a non-empty `Premises` is still detected (OCaml raises
while rendering the inner node). -/
theorem term_has_empty_premises_nested (t : Term) :
    term_has_empty_premises (.Premises [t, .Premises []]) = true := by
  rw [term_has_empty_premises]
  · simp [List.any, term_has_empty_premises_nil]
  · simp

end SpecTec.Backend.Lean.Render
