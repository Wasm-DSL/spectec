/-
Port of `spectec/src/backend-lean/backend.ml`, part 1 of 4: from the start of the file to `create_upd_exp` (types,
constructor names, deriving clauses, expressions, iterations, record/list updates). Parts 2-4: `Backend/Prem.lean`
(`make_left_zip` to `append_prems_to_term`), `Backend/Types.lean` (`create_typcase` to
`create_inductive_relation_construct`), `Backend.lean` (`create_def_construct` to `create_script`).

Effects
* The OCaml globals `analysis` (whole_file_analyses.ml) and `Il.Print.print_notes` (only used in failure messages)
  are the read-only context `Ctx`, passed explicitly. (The OCaml global `il_env` is gone: the backend no longer
  evaluates IL expressions, see `remove_overlapping_clauses` in `Backend/Types.lean`.)
* The OCaml global refs `used_derive_deceq`, `used_exp_arities`, `used_opt_arities` (this file) and
  `used_prem_arities` (Prem.lean) are the fields of the state record `Usage`; code that records them runs in
  `GenM = ResultS Usage`. Pure code that can only raise is in `Result` (lifted automatically).
* OCaml evaluation order is kept where it decides WHICH exception is raised first: constructor arguments, tuples,
  list literals and `^` operands are evaluated right to left (each site has a comment), `List.map` left to right.
  The recorded arities are only ever used as sets (`List.sort_uniq`), so their order is not observable.

Deviations (no behavioural difference)
* `create_upd_exp` (backend.ml:740-854): the OCaml flattens the path first and translates the segment expressions
  later, inside `go` (not structural in Lean). Here the mutual block builds the SAME segment list with each segment
  expression replaced by its not-yet-run translation action (`flatten_path_actions`, lemma
  `flatten_path_actions_eq`); `go` (`upd_go`, defined before the block) runs those actions exactly where the OCaml
  calls `create_exp`, so the order of effects and exceptions is unchanged. The local `counter` ref is threaded as an
  argument (`go` has one recursive call per level, `fresh ()` happens before it).
* `create_iter`'s local `create_zip` and `typed_binder_for_collection` / `typed_binder_for_index` and `create_typ`'s
  local `construct_prod` are top-level functions (same names).
* `subscript_of_int` takes a `Nat` (all callers pass arities and `i + 1`, never negative).
* `Backend_interpreter.Interpreter.builtin_hint_id` and `Middlend.Deftorel.axiom_hint_id` (used in Types.lean) are
  `SpecTec.Middlend.Hintids.builtin_hint_id` / `axiom_hint_id` (checked against the OCaml values by `Main.lean`).
-/
import SpecTec.Util.Source
import SpecTec.Util.Error
import SpecTec.Util.Monad
import SpecTec.Util.Lib
import SpecTec.Util.Wf
import SpecTec.Xl.Mixop
import SpecTec.Xl.Atom
import SpecTec.Il.Ast
import SpecTec.Il.Print
import SpecTec.Backend.Lean.Lean_ast
import SpecTec.Backend.Lean.Lean_builder
import SpecTec.Backend.Lean.Lean_utils
import SpecTec.Backend.Lean.Whole_file_analyses

namespace SpecTec.Backend.Lean.Backend
open SpecTec.Util.Source SpecTec.Util.Monad SpecTec.Util.Lib
open SpecTec.Util.Error (Exn Result failwith)
open SpecTec.Il.Ast
open SpecTec.Backend.Lean.Lean_ast SpecTec.Backend.Lean.Lean_builder SpecTec.Backend.Lean.Lean_utils
open SpecTec.Backend.Lean.Whole_file_analyses

/-! ## Context and state (the OCaml globals; no OCaml counterpart as such) -/

/-- The read-only OCaml globals: `!analysis` (set by `create_script`) and the `Il.Print` configuration
(`--print-il-notes`; only reaches failure messages). -/
structure Ctx where
  analysis : Whole_script_analysis
  print_cfg : SpecTec.Il.Print.Config := {}

/-- The OCaml global refs `used_derive_deceq` (backend.ml:164), `used_exp_arities` (259), `used_opt_arities` (265)
and `used_prem_arities` (947); all reset by `create_script`. -/
structure Usage where
  used_derive_deceq : Bool := false
  used_exp_arities : List Nat := []
  used_opt_arities : List Nat := []
  used_prem_arities : List Nat := []
  deriving Inhabited, Repr, DecidableEq

/-- The generation monad: may raise, records usage. -/
abbrev GenM := ResultS Usage

/-- OCaml: `let error at msg = Util.Error.error at "Lean4 translation" msg`. -/
def error {m : Type → Type} {α : Type} [MonadExcept Exn m] (at_ : Region) (msg : String) : m α :=
  SpecTec.Util.Error.error at_ "Lean4 translation" msg

-- NOT PORTED: `module NonEmptyList = Util.Lib.NonEmptyList` (Lean: `NonEmptyList` from `Util.Lib`).

/-- OCaml: `create_curried_func` (backend.ml:34). -/
def create_curried_func : List Term → Result Term
  | [] => failwith "create_curried_func: empty term_chain"
  | [t] => pure t
  | t :: ts => do
    let r ← create_curried_func ts
    pure (.FunType t r)

/-- OCaml: `create_numtyp` (backend.ml:40). -/
def create_numtyp (nt : Numtyp) : Term :=
  match nt with
  | .NatT => .Ident "Nat"
  | .IntT => .Ident "Int"
  | .RatT => .Ident "Rat"   -- no stdlib Rat in Lean 4, needs import
  | .RealT => .Ident "Real" -- same

/-- OCaml: the local `construct_prod` of `create_typ` (backend.ml:72). -/
def construct_prod : List Term → Result Term
  | [] => failwith "should have been handled by earlier case"
  | [t] => pure t
  | t :: ts => do
    let r ← construct_prod ts
    pure (.ProdType t r)

mutual
/-- OCaml: `create_iter_typ` (backend.ml:48). -/
def create_iter_typ (iter : Iter) (t : Typ) : Result Term :=
  match iter with
  | .Opt => do let t' ← create_typ t; pure (.FunApp (.Ident "Option") ⟨.Term t', []⟩)
  | .List => do let t' ← create_typ t; pure (.FunApp (.Ident "List") ⟨.Term t', []⟩)
  | .List1 => do let t' ← create_typ t; pure (.FunApp (.Ident "List") ⟨.Term t', []⟩)
  | .ListN _ _ => do let t' ← create_typ t; pure (.FunApp (.Ident "List") ⟨.Term t', []⟩)
termination_by 2 * sizeOf t + 1

/-- OCaml: `create_typ` (backend.ml:55). -/
def create_typ (t : Typ) : Result Term :=
  match t with
  | ⟨.VarT id [], _⟩ => pure (.Ident id.it)
  | ⟨.VarT id args, at_⟩ => do
    -- Genuine parameterised type application, e.g. list(valtype).
    -- TypA args are type arguments; ExpA/DefA/GramA are not valid here.
    let arg_terms ← args.attach.mapM (fun ⟨a, _⟩ =>
      match a with
      | ⟨.TypA typ, _⟩ => do let t' ← create_typ typ; pure (Argument.Term t')
      | _ => error at_ ("non-TypA arg in parameterised VarT: " ++ id.it))
    let nel ← NonEmptyList.from_list_unsafe arg_terms
    pure (.FunApp (.Ident id.it) nel)
  | ⟨.BoolT, _⟩ => pure (.Ident "Bool")
  | ⟨.NumT nt, _⟩ => pure (create_numtyp nt)
  | ⟨.TextT, _⟩ => pure (.Ident "String")
  | ⟨.TupT [], _⟩ => pure (.Ident "Unit")
  | ⟨.TupT id_typ_list, _⟩ => do
    let terms ← id_typ_list.attach.mapM (fun ⟨p, _⟩ => create_typ p.2)
    construct_prod terms
  | ⟨.IterT t' iter, _⟩ => create_iter_typ iter t'
termination_by 2 * sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem ‹_ ∈ args›; simp_all; omega)
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt_of_mem ‹_ ∈ id_typ_list›; omega)
end

/-- OCaml: `lean_id_char` (backend.ml:82). -/
def lean_id_char (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_'

/-- OCaml: `mixop_to_id` (backend.ml:87). Bracket atoms ({}, [], ()) are valid SpecTec mixop delimiters but not
Lean identifiers. Strip them; the enclosed arguments become explicit constructor parameters instead.
(OCaml filters bytes; a non-ASCII character's bytes are all ≥ 0x80 and never pass, as the character does here.) -/
def mixop_to_id (m : Mixop) : Result String :=
  let raw := SpecTec.Xl.Mixop.to_string_with (fun _ => "") "" m
  let id := String.ofList (raw.toList.filter lean_id_char)
  if id = "" then failwith ("mixop_to_id: empty Lean identifier from mixop \"" ++ raw ++ "\"")
  else pure id

/-- OCaml: `create_inductive_type_with_params_applied` (backend.ml:93). -/
def create_inductive_type_with_params_applied (parent_type : SpecTec.Il.Ast.Ident) (params : List Quant) :
    Result Term :=
  match params with
  | [] => pure (.Ident parent_type.it)
  | _ =>
    if params.all (fun p => match p with | ⟨.TypP _, _⟩ => true | _ => false) then do
      let args ← params.mapM (fun p => match p with
        | ⟨.TypP t, _⟩ => pure (Argument.Term (.Ident t.it))
        | _ => failwith "all params of a typecase should be TypP")
      let nel ← NonEmptyList.from_list_unsafe args
      pure (.FunApp (.Ident parent_type.it) nel)
    else failwith "all params of a typecase should be TypP"

/-- OCaml: `standard_deriving` (backend.ml:110). -/
def standard_deriving : _Deriving := { deriving_ := ["Inhabited", "BEq"], derive_deceq := true }
/-- OCaml: `extended_eq_deriving` (backend.ml:114). -/
def extended_eq_deriving : _Deriving :=
  { deriving_ := ["Inhabited", "BEq", "DecidableEq", "ReflBEq", "LawfulBEq"], derive_deceq := false }
/-- OCaml: `empty_deriving` (backend.ml:118). -/
def empty_deriving : _Deriving := { deriving_ := [], derive_deceq := false }

/-- OCaml: `deriving_for_category` (backend.ml:130): the `deriving` clause for each category. -/
def deriving_for_category (category : Deriving_category) : _Deriving :=
  match category with
  | .RelationCategory => empty_deriving
  | .PlainDataCategory | .PolymorphicDataCategory => extended_eq_deriving
  | .SelfNestedDataCategory | .MutualGroupDataCategory => standard_deriving

/-- OCaml: `deriving_of_id` (backend.ml:143): the precomputed category of `id`, as a `deriving` clause. -/
def deriving_of_id (ctx : Ctx) (id : SpecTec.Il.Ast.Ident) : Result _Deriving :=
  match ctx.analysis.deriving_categories.lookup id.it with
  | some category => pure (deriving_for_category category)
  | none => failwith ("deriving_of_id: " ++ id.it ++ " missing from whole-script deriving-category analysis")

-- `used_derive_deceq : bool ref` (backend.ml:164): the field `Usage.used_derive_deceq`.

/-- OCaml: `deceq_commands_for` (backend.ml:166): the trailing `DeriveDeceq` command for a type or mutual group,
if `deriving` calls for one; sets `used_derive_deceq`. -/
def deceq_commands_for (names : List String) (deriving_ : _Deriving) : GenM (List Command) :=
  if !deriving_.derive_deceq then pure []
  else match names with
    | [] => pure []
    | representative :: _ => do
      modify (fun u => { u with used_derive_deceq := true })
      pure [.DeriveDeceq ⟨representative, []⟩]

/-- OCaml: `create_unop_bool` (backend.ml:174). -/
def create_unop_bool (op : Unop) : Result Term :=
  match op with
  | .num .PlusOp => failwith "This should never be triggered, since we want to just write a plain number. create_exp should have a special case for `PlusOp."
  | .num .MinusOp => pure (.Ident "-")
  | .bool .NotOp => pure (.Ident "!")

/-- OCaml: `create_binop_bool` (backend.ml:183). -/
def create_binop_bool (op : Binop) : Term :=
  match op with
  | .bool .AndOp => .Ident "&&"
  | .bool .OrOp => .Ident "||"
  | .bool .ImplOp => .Ident "→"
  | .bool .EquivOp => .Ident "↔"
  | .num .AddOp => .Ident "+"
  | .num .SubOp => .Ident "-"
  | .num .MulOp => .Ident "*"
  | .num .DivOp => .Ident "/"
  | .num .ModOp => .Ident "%"
  | .num .PowOp => .Ident "^"

/-- OCaml: `create_binop_prop` (backend.ml:196). -/
def create_binop_prop (op : Binop) : Term :=
  match op with
  | .bool .AndOp => .Ident "∧"
  | .bool .OrOp => .Ident "∨"
  | .bool .ImplOp => .Ident "→"
  | .bool .EquivOp => .Ident "↔"
  | .num .AddOp => .Ident "+"
  | .num .SubOp => .Ident "-"
  | .num .MulOp => .Ident "*"
  | .num .DivOp => .Ident "/"
  | .num .ModOp => .Ident "%"
  | .num .PowOp => .Ident "^"

/-- OCaml: `create_cmpop_prop` (backend.ml:209). -/
def create_cmpop_prop (op : Cmpop) : Term :=
  match op with
  | .bool .EqOp => .Ident "="
  | .bool .NeOp => .Ident "≠"
  | .num .LtOp => .Ident "<"
  | .num .GtOp => .Ident ">"
  | .num .LeOp => .Ident "≤"
  | .num .GeOp => .Ident "≥"

/-- OCaml: `create_cmpop_bool` (backend.ml:218). -/
def create_cmpop_bool (op : Cmpop) : Term :=
  match op with
  | .bool .EqOp => .Ident "=="
  | .bool .NeOp => .Ident "!="
  | .num .LtOp => .Ident "<"
  | .num .GtOp => .Ident ">"
  | .num .LeOp => .Ident "≤"
  | .num .GeOp => .Ident "≥"

/-- OCaml: `create_optyp` (backend.ml:227; unused in the OCaml). -/
def create_optyp (t : Optyp) : Term :=
  match t with
  | .bool .BoolT => .Ident "Bool"
  | .num .NatT => .Ident "Nat"
  | .num .IntT => .Ident "Int"
  | .num .RatT => .Ident "Rat"
  | .num .RealT => .Ident "Real"

/-- OCaml: `create_atom` (backend.ml:235). -/
def create_atom (a : Atom) : Result String :=
  match a.it with
  | .Atom s => pure s
  | _ => failwith "expected Atom"

/-- OCaml: `type path_seg` (backend.ml:241). -/
inductive Path_seg where
  | DotSeg (a : Atom)
  | IdxSeg (e : Exp)
  | SliceSeg (e1 e2 : Exp)

/-- OCaml: `subscript_of_int` (backend.ml:247): each decimal digit `d` becomes U+2080+d. -/
def subscript_of_int (n : Nat) : String :=
  let sub_digit : Char → String := fun c =>
    match c with
    | '0' => "₀" | '1' => "₁" | '2' => "₂" | '3' => "₃" | '4' => "₄"
    | '5' => "₅" | '6' => "₆" | '7' => "₇" | '8' => "₈" | '9' => "₉"
    | c => String.singleton c
  String.join ((toString n).toList.map sub_digit)

/-- OCaml: `map_name_of_arity` (backend.ml:255). -/
def map_name_of_arity (n : Nat) : String :=
  if n = 1 then "Map" else "Map" ++ subscript_of_int n

-- `used_exp_arities : int list ref` (backend.ml:259): the field `Usage.used_exp_arities`.

/-- OCaml: `omap_name_of_arity` (backend.ml:261). -/
def omap_name_of_arity (n : Nat) : String :=
  if n = 1 then "OMap" else "OMap" ++ subscript_of_int n

-- `used_opt_arities : int list ref` (backend.ml:265): the field `Usage.used_opt_arities`.

/-! ## Helpers of `create_iter` and `create_upd_exp` (OCaml: local functions) -/

/-- OCaml: the local `elem_name_generator` of `create_iter` (backend.ml:506). -/
def elem_name_generator (id : SpecTec.Il.Ast.Ident) : String := id.it ++ "_elem"

/-- OCaml: the local `typed_binder_for_collection` of `create_iter` (backend.ml:526). -/
def typed_binder_for_collection (ide : SpecTec.Il.Ast.Ident × Exp) : Result Fun_binder := do
  let elem_typ ← match ide.2.note with
    | ⟨.IterT t _, _⟩ => pure t
    | _ => failwith "create_iter_exp: expected an iterated collection type"
  let ty ← create_typ elem_typ
  pure (.BracketedBinder_FB (.ExplicitParam ⟨.Ident_IOH (elem_name_generator ide.1), []⟩ ty))

/-- OCaml: the local `typed_binder_for_index` of `create_iter` (backend.ml:551). Always `Nat`, since this case
always uses `List.range`. -/
def typed_binder_for_index (idx : SpecTec.Il.Ast.Ident) : Fun_binder :=
  .BracketedBinder_FB (.ExplicitParam ⟨.Ident_IOH idx.it, []⟩ (.Ident "Nat"))

/-- OCaml: the local `go` of `create_zip` (backend.ml:598): `reversed_terms = [d, c, b, a]` gives
`a.map func |>.ap b |>.ap c |>.ap d`. -/
def create_zip_go (reversed_terms : List Term) (func : Term) : Result Term :=
  match reversed_terms with
  | [] => failwith "arity should never reach 0 here"
  | [term] => pure (.FunApp (.RightPipelineField term (.Ident "map")) ⟨.Term func, []⟩)
  | term :: rest => do
    let nested ← create_zip_go rest func
    pure (.FunApp (.RightPipelineField nested (.Ident "ap")) ⟨.Term term, []⟩)

/-- OCaml: the local `create_zip` of `create_iter` (backend.ml:576). -/
def create_zip (list_terms : List Term) (zipping_func : Term) : Result Term :=
  create_zip_go list_terms.reverse zipping_func

/-- OCaml: the local `create_list_modify` of `create_upd_exp` (backend.ml:762): `List.modify lst idx body`. -/
def create_list_modify (lst idx body : Term) : Term :=
  .FunApp (.DotProj (.Ident "List") (.Ident "modify")) ⟨.Term lst, [.Term idx, .Term body]⟩

/-- A path segment whose expressions are replaced by their not-yet-run translations (no OCaml counterpart; see the
header: it lets `create_upd_exp` translate the segment expressions at the same moment as the OCaml). -/
inductive Seg_action where
  | DotSeg (a : Atom)
  | IdxSeg (e : GenM Term)
  | SliceSeg (e1 e2 : GenM Term)

/-- OCaml: the local `go` of `create_upd_exp` (backend.ml:768); `counter` is the value of the local `counter` ref. -/
def upd_go (operation_on_old_val : Term → GenM Term) (prev : Term) (segs : List Seg_action) (counter : Nat) :
    GenM Term :=
  match segs with
  | [] => operation_on_old_val prev
  | [.DotSeg a] => do
    -- record `{l_val; is_private; term}` evaluated right to left: `term` (whose argument calls create_atom) first
    let f ← create_atom a
    let t ← operation_on_old_val (.DotProj prev (.Ident f))
    let f' ← create_atom a
    pure (.UpdateStruct prev [.AssignedField (.Ident_SILV f') false t])
  | .DotSeg a :: rest => do
    let field ← create_atom a
    let t ← upd_go operation_on_old_val (.DotProj prev (.Ident field)) rest counter
    pure (.UpdateStruct prev [.AssignedField (.Ident_SILV field) false t])
  | .IdxSeg e :: rest => do
    let counter' := counter + 1
    let v := "elem_" ++ toString counter'
    -- `create_list_modify prev (create_exp e) (simple_lambda v (go (Ident v) rest))`: arguments right to left
    let inner ← upd_go operation_on_old_val (.Ident v) rest counter'
    let et ← e
    pure (create_list_modify prev et (simple_lambda v inner))
  | .SliceSeg e1 e2 :: rest => do
    let e1_t ← e1
    let e2_t ← e2
    let drop_e1 : Term := .FunApp (.DotProj prev (.Ident "drop")) ⟨.Term e1_t, []⟩
    let old_slice : Term := .FunApp (.DotProj drop_e1 (.Ident "take")) ⟨.Term e2_t, []⟩
    let new_middle ← upd_go operation_on_old_val old_slice rest counter
    pure (.FunApp (.Ident "splice") ⟨.Term prev, [.Term new_middle, .Term e1_t]⟩)

/-- OCaml: the local `flatten_path` of `create_upd_exp` (backend.ml:747). -/
def flatten_path : Path → List Path_seg
  | ⟨.RootP, _, _⟩ => []
  | ⟨.DotP p' a, _, _⟩ => flatten_path p' ++ [.DotSeg a]
  | ⟨.IdxP p' e, _, _⟩ => flatten_path p' ++ [.IdxSeg e]
  | ⟨.SliceP p' e1 e2, _, _⟩ => flatten_path p' ++ [.SliceSeg e1 e2]

/-! ## Expressions (OCaml: `let rec create_exp … and create_iter … and create_arg … and create_upd_exp …`) -/

mutual
/-- OCaml: `create_exp` (backend.ml:268). -/
def create_exp (ctx : Ctx) (e : Exp) : GenM Term :=
  match e with
  | ⟨.VarE id, _, _⟩ => pure (.Ident id.it)
  | ⟨.BoolE b, _, _⟩ => pure (if b then .Ident "true" else .Ident "false")
  | ⟨.NumE n, _, _⟩ =>
    pure (.Num (match n with
      | .Nat n => .LeanNat n
      | .Int i => .LeanInt i
      | .Rat r => .LeanRat r
      | .Real r => .LeanReal r))
  | ⟨.TextE t, _, _⟩ => pure (.Text t)
  | ⟨.UnE (.num .PlusOp) _ e1, _, _⟩ => create_exp ctx e1
  | ⟨.UnE op _ e1, _, _⟩ => do
    let t1 ← create_exp ctx e1
    let f ← create_unop_bool op
    pure (.FunApp f ⟨.Term t1, []⟩)
  | ⟨.BinE op _ e1 e2, _, _⟩ => do
    -- constructor arguments right to left
    let t2 ← create_exp ctx e2
    let t1 ← create_exp ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (create_binop_bool op) (.Term t2))
  | ⟨.CmpE op _ e1 e2, _, _⟩ => do
    let t2 ← create_exp ctx e2
    let t1 ← create_exp ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (create_cmpop_bool op) (.Term t2))
  | ⟨.TupE exps, _, _⟩ => do
    let ts ← exps.attach.mapM (fun ⟨x, _⟩ => create_exp ctx x)
    pure (.Tuple ts)
  | ⟨.ProjE exp idx, _, _⟩ => do
    let length_of_exp : Nat :=
      match exp with
      | ⟨.TupE exps, _, _⟩ => exps.length
      | ⟨_, _, ⟨.TupT fields, _⟩⟩ => fields.length
      | _ => 1
    -- For a 1-element "tuple", the Lean backend generates proj_ functions returning the value directly (not
    -- wrapped in a product), so projecting field 0 is a no-op.
    let selector_elems : List String :=
      if length_of_exp ≤ 1 then []
      else
        -- Right-nested Lean tuples: idx twos, then "1" unless last element
        let twos := List.replicate idx "2"
        if idx = length_of_exp - 1 then twos else twos ++ ["1"]
    let t ← create_exp ctx exp
    pure (selector_elems.foldl (fun acc selector_elem => .DotProj acc (.Ident selector_elem)) t)
  | ⟨.CaseE mixop exp _, _, note⟩ => do
    let mixop_args : List Term ← match exp with
      | ⟨.TupE exps, _, _⟩ => exps.attach.mapM (fun ⟨x, _⟩ => create_exp ctx x)
      | x => do let t ← create_exp ctx x; pure [t]
    -- Qualify with the variant type name from the IL note (direct VariantT, or an alias that resolves to one);
    -- everything else gets leading-dot notation. `^` operands right to left: `mixop_to_id` first.
    let namespaced_mixop : Term ← match note with
      | ⟨.VarT id _, _⟩ =>
        if ctx.analysis.variant_type_names.contains id.it then do
          let c ← mixop_to_id mixop
          pure (.Ident (id.it ++ "." ++ c))
        else
          match ctx.analysis.alias_to_variant_map.lookup id.it with
          | some variant_name => do
            let c ← mixop_to_id mixop
            pure (.Ident (variant_name ++ "." ++ c))
          | none => do
            let c ← mixop_to_id mixop
            pure (.LeadingDot (.Ident c))
      | _ => do
        let c ← mixop_to_id mixop
        pure (.LeadingDot (.Ident c))
    if mixop_args.length = 0 then pure namespaced_mixop
    else do
      let nel ← NonEmptyList.from_list_unsafe (mixop_args.map Argument.Term)
      pure (.FunApp namespaced_mixop nel)
  | ⟨.UncaseE exp _mixop, _, _⟩ =>
    error exp.at_ "Uncase should have been eliminated by uncase-removal pass!"
  | ⟨.OptE (some exp), _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.FunApp (.Ident "some") ⟨.Term t, []⟩)
  | ⟨.OptE none, _, _⟩ => pure (.Ident "none")
  | ⟨.TheE exp, _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.FunApp (.DotProj (.Ident "Option") (.Ident "get!")) ⟨.Term t, []⟩)
  | ⟨.StrE struct_fields _, _, note⟩ => do
    -- per field: the pair `(create_atom atom, create_exp exp)` right to left
    let field_terms ← struct_fields.attach.mapM (fun ⟨f, _⟩ => do
      let v ← create_exp ctx f.2
      let n ← create_atom f.1
      pure (n, v))
    -- Annotate with the struct's type from the IL note so Lean can infer the struct type.
    let ann ← create_typ note
    pure (.Struct (field_terms.map (fun fv => .AssignedField (.Ident_SILV fv.1) false fv.2)) (some ann))
  | ⟨.DotE exp atom, _, _⟩ => do
    let a ← create_atom atom
    let t ← create_exp ctx exp
    pure (.DotProj t (.Ident a))
  | ⟨.CompE e1 e2, _, _⟩ => do
    let t2 ← create_exp ctx e2
    let t1 ← create_exp ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (.Ident "++") (.Term t2))
  | ⟨.ListE exps, _, _⟩ => do
    let ts ← exps.attach.mapM (fun ⟨x, _⟩ => create_exp ctx x)
    pure (.List ts)
  | ⟨.LiftE option_term, _, _⟩ => do
    let t ← create_exp ctx option_term
    pure (.FunApp (.DotProj (.Ident "Option") (.Ident "toList")) ⟨.Term t, []⟩)
  | ⟨.MemE e1 e2, _, _⟩ => do
    -- list literal `[Term (create_exp e2); Term (create_exp e1)]`: right to left, so `e1` first
    let t1 ← create_exp ctx e1
    let t2 ← create_exp ctx e2
    pure (.FunApp (.DotProj (.Ident "List") (.Ident "contains")) ⟨.Term t2, [.Term t1]⟩)
  | ⟨.LenE e1, _, _⟩ => do
    let t ← create_exp ctx e1
    pure (.FunApp (.DotProj (.Ident "List") (.Ident "length")) ⟨.Term t, []⟩)
  | ⟨.CatE e1 e2, _, _⟩ => do
    let t2 ← create_exp ctx e2
    let t1 ← create_exp ctx e1
    pure (.BinaryInfixFunApp (.Term t1) (.Ident "++") (.Term t2))
  | ⟨.IdxE e1 e2, _, _⟩ => do
    -- record `{collection; index; index_type}` right to left: `index` first
    let t2 ← create_exp ctx e2
    let t1 ← create_exp ctx e1
    pure (.Index t1 t2 .Unsafe)
  | ⟨.SliceE e1 e2 e3, _, _⟩ => do
    -- SliceE(xs, from, len): xs[from : from+len]; Lean's xs[i:j] gives Subarray, so use List combinators.
    -- Nested list literals right to left: e1, e2, then e3.
    let t1 ← create_exp ctx e1
    let t2 ← create_exp ctx e2
    let t3 ← create_exp ctx e3
    pure (.FunApp (.DotProj (.Ident "List") (.Ident "take"))
      ⟨.Term t3, [.Term (.FunApp (.DotProj (.Ident "List") (.Ident "drop")) ⟨.Term t2, [.Term t1]⟩)]⟩)
  | ⟨.UpdE e1 p e2, _, _⟩ => create_upd_exp ctx e1 p (fun _ => create_exp ctx e2)
  | ⟨.ExtE e1 p e2, _, _⟩ =>
    let concat_old_term_to_new_list_exp : Term → GenM Term := fun existing_term => do
      let t2 ← create_exp ctx e2
      pure (.BinaryInfixFunApp (.Term existing_term) (.Ident "++") (.Term t2))
    match e2 with
    | ⟨.ListE _, _, _⟩ => create_upd_exp ctx e1 p concat_old_term_to_new_list_exp
    | ⟨.VarE _, _, _⟩ => create_upd_exp ctx e1 p concat_old_term_to_new_list_exp
    | _ => failwith ("ExtE must take a list as the new value" ++ " (got: " ++
        SpecTec.Il.Print.string_of_exp ctx.print_cfg e2 ++ ")")
  | ⟨.IfE if_exp then_exp else_exp, _, _⟩ => do
    -- record `{cond; then_branch; else_branch}` right to left
    let te ← create_exp ctx else_exp
    let tt ← create_exp ctx then_exp
    let tc ← create_exp ctx if_exp
    pure (.IfThenElse tc tt te)
  | ⟨.CallE id args, _, _⟩ => do
    let func : Term := .Ident id.it
    let arg_terms ← args.attach.mapM (fun ⟨a, _⟩ => do let t ← create_arg ctx a; pure (Argument.Term t))
    match arg_terms with
    | [] => pure func
    | a :: as_ => pure (.FunApp func ⟨a, as_⟩)
  | ⟨.IterE exp iterexp, _, _⟩ => create_iter ctx exp iterexp
  | ⟨.CvtE exp .IntT .NatT, _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.FunApp (.DotProj (.Ident "Int") (.Ident "toNat")) ⟨.Term t, []⟩)
  | ⟨.CvtE exp .RatT .NatT, _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.FunApp (.Ident "rat_to_nat") ⟨.Term t, []⟩)
  | ⟨.CvtE exp .RealT .NatT, _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.FunApp (.Ident "rat_to_nat") ⟨.Term t, []⟩)
  | ⟨.CvtE exp _numtyp1 numtyp2, _, _⟩ => do
    let t ← create_exp ctx exp
    pure (.BinaryInfixFunApp (.Term t) (.Ident ":") (.Term (create_numtyp numtyp2)))
  | _ => failwith "not implemented yet for create_exp"
termination_by sizeOf e

/-- OCaml: `create_iter` (backend.ml:463), e.g. `(a.map (fun w x y z => w + x + y + z)).ap b |>.ap c |>.ap d`. -/
def create_iter (ctx : Ctx) (exp : Exp) (iterexp : Iterexp) : GenM Term :=
  match iterexp with
  | (iter, id_exp_list) => do
    let arity := id_exp_list.length
    -- Renaming happens at the Lean-term level, after `exp` is converted; only real collection elements are
    -- substituted (to their `_elem`-suffixed name), never the synthetic index.
    let body : Term ← do
      let substs := id_exp_list.map (fun ide => (ide.1.it, Term.Ident (elem_name_generator ide.1)))
      let t ← create_exp ctx exp
      pure (subst_lean_term substs t)
    let collections ← id_exp_list.attach.mapM (fun ⟨ide, _⟩ => create_exp ctx ide.2)
    match arity, iter with
    | 0, .ListN n_exp none => do
      -- List.replicate n_exp exp (list literal right to left: `exp` first)
      let te ← create_exp ctx exp
      let tn ← create_exp ctx n_exp
      pure (.FunApp (.DotProj (.Ident "List") (.Ident "replicate")) ⟨.Term tn, [.Term te]⟩)
    | 0, .ListN n_exp (some idx) => do
      -- List.range n_exp |>.map (fun idx => exp)
      let tn ← create_exp ctx n_exp
      pure (.FunApp
        (.RightPipelineField (.FunApp (.DotProj (.Ident "List") (.Ident "range")) ⟨.Term tn, []⟩) (.Ident "map"))
        ⟨.Term (.Lambda ⟨typed_binder_for_index idx, []⟩ body), []⟩)
    | arity + 1, .List | arity + 1, .List1 | arity + 1, .ListN _ none => do
      let params ← id_exp_list.mapM (fun ide => (typed_binder_for_collection ide : GenM Fun_binder))
      let params' ← NonEmptyList.from_list_unsafe params
      let lambda_func : Term := .Lambda params' body
      modify (fun u => { u with used_exp_arities := (arity + 1) :: u.used_exp_arities })
      pure (.FunApp (.Ident (map_name_of_arity (arity + 1))) ⟨.Term lambda_func, collections.map Argument.Term⟩)
    | arity + 1, .Opt => do
      let params ← id_exp_list.mapM (fun ide => (typed_binder_for_collection ide : GenM Fun_binder))
      let params' ← NonEmptyList.from_list_unsafe params
      let lambda_func : Term := .Lambda params' body
      modify (fun u => { u with used_opt_arities := (arity + 1) :: u.used_opt_arities })
      pure (.FunApp (.Ident (omap_name_of_arity (arity + 1))) ⟨.Term lambda_func, collections.map Argument.Term⟩)
    | _ + 1, .ListN n_exp (some idx) => do
      let tn ← create_exp ctx n_exp
      let range_term : Term := .FunApp (.DotProj (.Ident "List") (.Ident "range")) ⟨.Term tn, []⟩
      let params ← id_exp_list.mapM (fun ide => (typed_binder_for_collection ide : GenM Fun_binder))
      let lambda_with_index : Term := .Lambda ⟨typed_binder_for_index idx, params⟩ body
      create_zip (range_term :: collections) lambda_with_index
    | _, _ => failwith "other cases should not exist!"
termination_by sizeOf exp + sizeOf iterexp
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := SpecTec.Util.Wf.sizeOf_snd_lt_of_mem ‹_ ∈ id_exp_list›; omega)

/-- OCaml: `create_arg` (backend.ml:715). -/
def create_arg (ctx : Ctx) (arg : Arg) : GenM Term :=
  match arg with
  | ⟨.ExpA exp, _⟩ => create_exp ctx exp
  | ⟨.TypA typ, _⟩ => create_typ typ
  | ⟨.DefA id, _⟩ => pure (.Ident id.it)
  | ⟨.GramA _, _⟩ => failwith "not implemented yet"
termination_by sizeOf arg

/-- `flatten_path` with each segment expression replaced by its translation action (no OCaml counterpart; lemma
`flatten_path_actions_eq`). -/
def flatten_path_actions (ctx : Ctx) (p : Path) : List Seg_action :=
  match p with
  | ⟨.RootP, _, _⟩ => []
  | ⟨.DotP p' a, _, _⟩ => flatten_path_actions ctx p' ++ [.DotSeg a]
  | ⟨.IdxP p' e, _, _⟩ => flatten_path_actions ctx p' ++ [.IdxSeg (create_exp ctx e)]
  | ⟨.SliceP p' e1 e2, _, _⟩ => flatten_path_actions ctx p' ++ [.SliceSeg (create_exp ctx e1) (create_exp ctx e2)]
termination_by sizeOf p

/-- OCaml: `create_upd_exp` (backend.ml:740): `go (create_exp root) (flatten_path p)` (arguments right to left:
the path is flattened first, then the root is translated). -/
def create_upd_exp (ctx : Ctx) (root : Exp) (p : Path) (operation_on_old_val : Term → GenM Term) : GenM Term := do
  let segs := flatten_path_actions ctx p
  let r ← create_exp ctx root
  upd_go operation_on_old_val r segs 0
termination_by sizeOf root + sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals (cases p; cases root; simp; omega)
end

/-! ## Sanity lemmas -/

/-- The segment actions are the OCaml `flatten_path` with each expression replaced by its translation. -/
def seg_action (ctx : Ctx) : Path_seg → Seg_action
  | .DotSeg a => .DotSeg a
  | .IdxSeg e => .IdxSeg (create_exp ctx e)
  | .SliceSeg e1 e2 => .SliceSeg (create_exp ctx e1) (create_exp ctx e2)

theorem flatten_path_actions_eq (ctx : Ctx) (p : Path) :
    flatten_path_actions ctx p = (flatten_path p).map (seg_action ctx) := by
  match p with
  | ⟨.RootP, _, _⟩ => simp [flatten_path_actions, flatten_path]
  | ⟨.DotP p' a, _, _⟩ =>
    rw [flatten_path_actions, flatten_path, flatten_path_actions_eq ctx p']; simp [seg_action]
  | ⟨.IdxP p' e, _, _⟩ =>
    rw [flatten_path_actions, flatten_path, flatten_path_actions_eq ctx p']; simp [seg_action]
  | ⟨.SliceP p' e1 e2, _, _⟩ =>
    rw [flatten_path_actions, flatten_path, flatten_path_actions_eq ctx p']; simp [seg_action]

/-- `mixop_to_id` returns a non-empty identifier made of `[A-Za-z0-9_]` only. -/
theorem mixop_to_id_ok (m : Mixop) (s : String) (h : mixop_to_id m = .ok s) :
    s ≠ "" ∧ s.toList.all lean_id_char = true := by
  unfold mixop_to_id at h
  dsimp only at h
  split at h
  · simp [failwith, throw, throwThe, MonadExceptOf.throw] at h
  · rename_i hne
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨hne, ?_⟩
    simp [List.all_filter]

theorem map_name_of_arity_one : map_name_of_arity 1 = "Map" := rfl
theorem omap_name_of_arity_one : omap_name_of_arity 1 = "OMap" := rfl
example : map_name_of_arity 12 = "Map₁₂" := by decide

/-- `deceq_commands_for` sets `used_derive_deceq` exactly when it emits a command, and changes nothing else. -/
theorem deceq_commands_for_run (names : List String) (d : _Deriving) (u : Usage) :
    (deceq_commands_for names d).run u =
      if d.derive_deceq ∧ names ≠ [] then
        (.ok [.DeriveDeceq ⟨names.head!, []⟩], { u with used_derive_deceq := true })
      else (.ok [], u) := by
  unfold deceq_commands_for
  cases hd : d.derive_deceq <;> cases names <;> simp <;> rfl

/-- The type of a list iteration is `List`, whatever the kind of list iteration. -/
theorem create_iter_typ_list (t : Typ) (iter : Iter) (h : iter ≠ .Opt) :
    create_iter_typ iter t = (do let t' ← create_typ t; pure (.FunApp (.Ident "List") ⟨.Term t', []⟩)) := by
  cases iter <;> simp_all [create_iter_typ]

theorem create_curried_func_singleton (t : Term) : create_curried_func [t] = .ok t := rfl

theorem create_curried_func_ne_nil (ts : List Term) (h : ts ≠ []) : ∃ r, create_curried_func ts = .ok r := by
  induction ts with
  | nil => exact absurd rfl h
  | cons t ts ih =>
    cases ts with
    | nil => exact ⟨t, rfl⟩
    | cons t' ts' =>
      obtain ⟨r, hr⟩ := ih (by simp)
      exact ⟨.FunType t r, by simp [create_curried_func, hr]; rfl⟩

end SpecTec.Backend.Lean.Backend
