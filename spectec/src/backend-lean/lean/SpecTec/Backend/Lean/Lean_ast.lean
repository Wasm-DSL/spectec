/-
Port of `spectec/src/backend-lean/lean_ast.ml` ("A tiny subset of the grammar of Lean4").

Every type of lean_ast.ml is ported, ALL constructors are kept (also the never-built ones, so that the renderer and
the builders can be put side by side with the OCaml, 1:1).

NAMING
* types: first letter capitalised, the rest unchanged (`let_pat_decl` is `Let_pat_decl`). The OCaml author's own
  refactoring types keep their leading underscore: `_index_type` is `_Index_type`, `_numtype` is `_Numtype`,
  `_params` is `_Params`, `_def` is `_Def`, `_script` is `_Script`, ... (and `_ident_or_hole` is `_Ident_or_hole`).
  `type hole = Hole` is `inductive Hole | Hole`, so the OCaml `Hole Hole` is `.Hole .Hole`.
* constructors are unchanged (`FunApp`, `Ident_FB`, `LeanNat`, ...). The only changes forced by Lean keywords:
  `Sort` `Type` `Prop` of the term type are `Sort_`, `Type_`, `Prop_`; record fields `unsafe`, `noncomputable`,
  `deriving`, `universe` of the OCaml records are `unsafe_`, `noncomputable_`, `deriving_`, `universe_`.
* OCaml inline records (`Struct {fields; type_annotation}`, `Lambda {params; body}`, `DefAsgn {modifier; id; ...}`)
  become constructors with NAMED, POSITIONAL arguments in the order of the OCaml fields: `.Struct fields type_annotation`.
* OCaml record types (`let_pat_decl`, `decl_modifier`, `_inductive`, ...) are Lean `structure`s with the OCaml field names.
* `'a non_empty_list` is `Util.Lib.NonEmptyList.T` (`⟨head, tail⟩`), written out in full in the mutual block so that it
  stays a nested occurrence; `Non_empty_list α` is an `abbrev` for it for use outside the block.
* `tactic_seq = tactic list` is the `abbrev Tactic_seq` (after the block); inside the block it is written `List Tactic`.
* The `argument` wrapper (`type argument = Term of term`) IS kept (`Argument.Term`), 1:1 with the OCaml:
  `Term (Ident "x")` is `.Term (.Ident "x")`.
* Numbers: `LeanNat` carries a `Nat` (the OCaml invariant "non-negative" is a type invariant, as in `Xl.Num.Num.Nat`),
  `LeanInt` an `Int`, `LeanRat` an `Xl.Num.Q`, `LeanReal` a `Float`. OCaml `int` payloads (`LevelLit`, `Num_SILV`,
  `priority`) are `Int`.

The derived `BEq` is OCaml's `=` on the AST (it is `partial`-based and opaque in proofs on the nested types); `Float` payloads make `DecidableEq` unavailable on `Term` and everything that contains it.
-/
import SpecTec.Util.Lib
import SpecTec.Xl.Num

namespace SpecTec.Backend.Lean.Lean_ast
open SpecTec.Util.Lib SpecTec.Xl.Num

abbrev Doc_comment := String
abbrev Decl_id := String
abbrev Ident := String

/-- `type hole = Hole` -/
inductive Hole where
  | Hole
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `'a non_empty_list = 'a Util.Lib.NonEmptyList.t` -/
abbrev Non_empty_list (α : Type) := NonEmptyList.T α

/-- TODO: check again (OCaml comment). Never built by the backend. -/
inductive Level where
  | LevelLit (n : Int)         -- 0, 1, 2, ...
  | LevelVar (v : Ident)       -- u, v
  deriving BEq, DecidableEq, Repr, Inhabited

inductive _Index_type where
  | Plain
  | Option
  | Unsafe
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `letOpt ::= "nondep" | "postponeValue" | "usedOnly" | "zeta" | "generalize"` (OCaml `let_opt`, part of the mutual
block there; it does not mention `term`, so it is declared before the block here). -/
inductive Let_opt where
  | Nondep
  | PostponeValue
  | UsedOnly
  | Zeta
  | Generalize
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `letConfigItem` (OCaml `let_config_item`; declared before the block like `Let_opt`). -/
inductive Let_config_item where
  | LetOptPos (o : Let_opt)      -- + letOpt
  | LetOptNeg (o : Let_opt)      -- - letOpt
  | LetOptEq (id : Ident)        -- (eq := binderIdent)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- OCaml `struct_inst_l_val` (declared before the block: it does not mention `term`). -/
inductive Struct_inst_l_val where
  | Ident_SILV (id : Ident)
  | Num_SILV (n : Int)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- OCaml `_numtype` (declared before the block: it does not mention `term`). -/
inductive _Numtype where
  | LeanNat (n : Nat)
  | LeanInt (i : Int)
  | LeanRat (q : Q)
  | LeanReal (r : Float)
  deriving BEq, Repr, Inhabited

/-- OCaml `_ident_or_hole` (declared before the block: it does not mention `term`). -/
inductive _Ident_or_hole where
  | Ident_IOH (id : Ident)
  | Hole_IOH (h : Hole)
  deriving BEq, DecidableEq, Repr, Inhabited

mutual

inductive Term where
  | Hole (h : Hole)
  | FunType (a b : Term)          -- this is the X -> Y type, whereas Lambda is the concrete fun x => y
  | Ident (id : Ident)
  | Sort_ (l : Level)
  | Type_ (l : Option Level)
  | Prop_
  | ProdType (a b : Term)
  | FunApp (f : Term) (args : NonEmptyList.T Argument)
  | FunAppEllipsis (f : Term) (args : List Argument)
  | Num (n : _Numtype)
  | Text (s : String)
  /-- `BinaryInfixFunApp (lhs, op, rhs)`: `x + y` (does not exist in core Lean 4 grammar). -/
  | BinaryInfixFunApp (a1 : Argument) (op : Term) (a2 : Argument)
  | Tuple (ts : List Term)
  | DotProj (t : Term) (field : Term)
  | LeadingDot (t : Term)
  | Struct (fields : List Struct_inst_field) (type_annotation : Option Term)
  | List (ts : List Term)
  | Index (collection : Term) (index : Term) (index_type : _Index_type)
  | Slice (collection : Term) (bounds : _Slice_bounds)
  | UpdateStruct (struct_to_update : Term) (fields_to_update : List Struct_inst_field)
  | Lambda (params : NonEmptyList.T Fun_binder) (body : Term)
  | IfThenElse (cond : Term) (then_branch : Term) (else_branch : Term)
  | Match (match_terms : List Term) (cases : List (List Term × Term))
  | By (tacs : List Tactic)                       -- by tacticSeq
  | RightPipelineField (t1 t2 : Term)             -- t1 |>.t2
  | AnonymousApp                                  -- (· ·): apply first arg to second
  /-- `∀ x ∈ xs, P x`: `var` is the bound element variable, `collection` the list, `body` the proposition. -/
  | BoundedForall (var : Ident) (collection : Term) (body : Term)
  | Not (t : Term)
  | Sorry                                         -- renders `sorry` (OCaml: `Sorry`, formerly `MyApologies`)
  /-- Not Lean grammar; non-empty by convention, the LAST element is the conclusion. -/
  | Premises (lines : List Term)
  | Let (let_config : List Let_config_item) (let_decl : Let_decl) (body : Term)

/-- `letPatDecl ::= term (":" term)? ":=" term`. (A `structure`: OCaml `let_pat_decl`.) -/
structure Let_pat_decl where
  pat : Term
  type_ : Option Term
  value : Term

inductive Let_decl where
  | LetPatDecl (d : Let_pat_decl)

inductive Fun_binder where
  | Ident_FB (id : Ident)
  | BracketedBinder_FB (bb : Bracketed_binder)
  | Hole_FB

inductive _Slice_bounds where
  | SliceFrom (e : Term)
  | SliceTo (e : Term)
  | SliceBetween (e1 e2 : Term)

inductive Struct_inst_field where
  | Ident_SIF (id : Ident)
  | AssignedField (l_val : Struct_inst_l_val) (is_private : Bool) (term : Term)

inductive Argument where
  | Term (t : Term)

inductive Bracketed_binder where
  | ExplicitParam (ids : NonEmptyList.T _Ident_or_hole) (t : Term)
  | OptAutoParam (ids : NonEmptyList.T _Ident_or_hole) (t1 t2 : Term)
  | ImplicitParam (ids : NonEmptyList.T _Ident_or_hole) (t : Term)
  | InstanceParam (t : Term)                       -- [BEq X]: anonymous instance binder

inductive Tactic where
  | TacticExact (t : Term)                         -- exact <term>
  | TacticIntros (ids : List Ident)                -- intros [x y z ...]
  | TacticAssumption                               -- assumption
  | TacticFirst (seqs : List (List Tactic))        -- first | seq | seq | ...

end

deriving instance BEq, Repr for Term
deriving instance BEq, Repr for Let_pat_decl
deriving instance BEq, Repr for Let_decl
deriving instance BEq, Repr for Fun_binder
deriving instance BEq, Repr for _Slice_bounds
deriving instance BEq, Repr for Struct_inst_field
deriving instance BEq, Repr for Argument
deriving instance BEq, Repr for Bracketed_binder
deriving instance BEq, Repr for Tactic

instance : Inhabited Term := ⟨.Prop_⟩
instance : Inhabited Let_pat_decl := ⟨⟨default, none, default⟩⟩
instance : Inhabited Let_decl := ⟨.LetPatDecl default⟩
instance : Inhabited Fun_binder := ⟨.Hole_FB⟩
instance : Inhabited _Slice_bounds := ⟨.SliceFrom default⟩
instance : Inhabited Struct_inst_field := ⟨.Ident_SIF ""⟩
instance : Inhabited Argument := ⟨.Term default⟩
instance : Inhabited Bracketed_binder := ⟨.InstanceParam default⟩
instance : Inhabited Tactic := ⟨.TacticAssumption⟩

/-- OCaml `_params` (after the block: `Bracketed_binder` is in it). -/
inductive _Params where
  | Ident_P (id : Ident)
  | Hole_P (h : Hole)
  | BracketedBinder (bb : Bracketed_binder)
  deriving BEq, Repr, Inhabited

/-- OCaml `decl_sig`: a type is REQUIRED. -/
abbrev Decl_sig := List _Params × Term
/-- OCaml `opt_decl_sig`. -/
abbrev Opt_decl_sig := List _Params × Option Term
/-- OCaml `tactic_seq` (separated by `;` or newlines). -/
abbrev Tactic_seq := List Tactic

inductive Visibility where
  | Private
  | Protected
  | Public
  deriving BEq, DecidableEq, Repr, Inhabited

/-- (sic, as in the OCaml: `recursion_modifer`) -/
inductive Recursion_modifer where
  | Partial
  | NonRec
  deriving BEq, DecidableEq, Repr, Inhabited

structure Decl_modifier where
  comment : Option Doc_comment
  visibility : Option Visibility
  noncomputable_ : Bool
  unsafe_ : Bool
  recursion_modifer : Option Recursion_modifer
  deriving BEq, DecidableEq, Repr, Inhabited

structure _Deriving where
  deriving_ : List Ident
  derive_deceq : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `derive_deceq` command payload (custom command of `ExtendedDeriveDecEq.lean`): `ident+`. -/
abbrev _Derive_deceq := NonEmptyList.T Ident

abbrev _Def_case := Term × Term

inductive _Def where
  | DefAsgn (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : Term)
  | DefCases (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : List _Def_case)
  | DefStruct (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : List Struct_inst_field)
  deriving BEq, Repr, Inhabited

structure _Inductive_case where
  modifier : Decl_modifier
  id : Ident
  signature : Opt_decl_sig
  deriving BEq, Repr, Inhabited

structure _Inductive where
  modifier : Decl_modifier
  id : Decl_id
  signature : Opt_decl_sig
  cases : List _Inductive_case
  deriving_ : _Deriving
  deriving BEq, Repr, Inhabited

inductive _Abbrev where
  | AbbrevAsgn (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : Term)
  | AbbrevCases (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : List _Def_case)
  deriving BEq, Repr, Inhabited

inductive Struct_field where
  | StructSimpleBinder (modifier : Decl_modifier) (id : Ident) (signature : Opt_decl_sig)
  deriving BEq, Repr, Inhabited

structure _Structure where
  modifier : Decl_modifier
  id : Decl_id
  binders : List Bracketed_binder
  universe_ : Option Term
  constructor : Option (Decl_modifier × Ident)
  fields : List Struct_field
  deriving_ : _Deriving
  deriving BEq, Repr, Inhabited

structure Opaque where
  modifier : Decl_modifier
  id : Decl_id
  signature : Decl_sig
  rhs : Option Term
  deriving BEq, Repr, Inhabited

/-- OCaml `mutual` (two subtypes: all inductives/structures, or all defs/abbrevs). -/
inductive Mutual where
  | MutualInductiveStructure (inds : List _Inductive) (structs : List _Structure)
  | MutualDefAbbrev (defs : List _Def) (abbrevs : List _Abbrev)
  deriving BEq, Repr, Inhabited

structure Instance where
  modifier : Decl_modifier
  priority : Option Int          -- (priority := N), optional
  id : Option Decl_id            -- optional name
  signature : Decl_sig           -- type is REQUIRED for instance
  body : List Struct_inst_field  -- the `where` fields
  deriving BEq, Repr, Inhabited

structure _Theorem where
  modifier : Decl_modifier
  id : Decl_id
  signature : Decl_sig
  proof : Term
  deriving BEq, Repr, Inhabited

/-- NB: no modifier, so no doc comment. -/
structure Axiom where
  id : Decl_id
  signature : Decl_sig
  deriving BEq, Repr, Inhabited

inductive Command where
  | Def (d : _Def)
  | Inductive (i : _Inductive)
  | Abbrev (a : _Abbrev)
  | Structure (s : _Structure)
  | Opaque (o : Opaque)
  | Mutual (m : Mutual)
  | Instance (i : Instance)
  | Theorem (t : _Theorem)
  | DeriveDeceq (d : _Derive_deceq)
  | Axiom (a : Axiom)
  deriving BEq, Repr, Inhabited

abbrev _Imports := List Ident

/-- The whole generated file, imports then commands. -/
structure _Script where
  imports : _Imports
  commands : List Command
  deriving BEq, Repr, Inhabited

end SpecTec.Backend.Lean.Lean_ast
