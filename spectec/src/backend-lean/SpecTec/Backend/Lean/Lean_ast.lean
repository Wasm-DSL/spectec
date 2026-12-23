/-
The Lean syntax tree that the backend builds and `Render.lean` prints ("A tiny subset of the grammar of Lean4"): a
port of OCaml `lean_ast.ml` (at commit 2de84414c, see `Backend.lean`).

The types of lean_ast.ml are ported with the constructors and fields that the backend builds. Pruned (never built, so
the output does not depend on them): the types `level`, `let_opt`, `let_config_item`, `_slice_bounds`, `visibility`,
`recursion_modifer` and `_def_case`; the constructors `Sort`, `FunAppEllipsis` and `Slice` of `term`, `OptAutoParam`,
`Ident_SIF`, `Num_SILV`, `Plain` and `Option` of `_index_type`, `Hole_IOH`, `Ident_P`, `Hole_P`, `DefCases` and
`AbbrevCases`; the level of `Type` (always `None`), the `let_config` of `Let` (always `[]`) and the `visibility` and
`recursion_modifer` of `decl_modifier` (always `None`).

NAMING
* types: first letter capitalised, the rest unchanged (`let_pat_decl` is `Let_pat_decl`). The OCaml author's own
  refactoring types keep their leading underscore: `_index_type` is `_Index_type`, `_numtype` is `_Numtype`,
  `_params` is `_Params`, `_def` is `_Def`, `_script` is `_Script`, ... (and `_ident_or_hole` is `_Ident_or_hole`).
  `type hole = Hole` is `inductive Hole | Hole`, so the OCaml `Hole Hole` is `.Hole .Hole`.
* constructors are unchanged (`FunApp`, `Ident_FB`, `LeanNat`, ...). The only changes forced by Lean keywords:
  `Type` `Prop` of the term type are `Type_`, `Prop_`; record fields `unsafe`, `noncomputable`,
  `deriving`, `universe` of the OCaml records are `unsafe_`, `noncomputable_`, `deriving_`, `universe_`.
* OCaml inline records (`Struct {fields; type_annotation}`, `Lambda {params; body}`, `DefAsgn {modifier; id; ...}`)
  become constructors with NAMED, POSITIONAL arguments in the order of the OCaml fields: `.Struct fields type_annotation`.
* OCaml record types (`let_pat_decl`, `decl_modifier`, `_inductive`, ...) are Lean `structure`s with the OCaml field names.
* `'a non_empty_list` is `Util.Lib.NonEmptyList.T` (`⟨head, tail⟩`), written out in full so that it stays a nested
  occurrence in the mutual block.
* `tactic_seq = tactic list` is written `List Tactic`.
* The `argument` wrapper (`type argument = Term of term`) IS kept (`Argument.Term`), 1:1 with the OCaml:
  `Term (Ident "x")` is `.Term (.Ident "x")`.
* Numbers: `LeanNat` carries a `Nat` (the OCaml invariant "non-negative" is a type invariant, as in `Xl.Num.Num.Nat`),
  `LeanInt` an `Int`, `LeanRat` an `Xl.Num.Q`, `LeanReal` a `Float`. The OCaml `int` of `priority` is an `Int`.
-/
import SpecTec.Backend.Lean.Util
import SpecTec.Il.Ast

namespace SpecTec.Backend.Lean.Lean_ast
open SpecTec.Util.Lib SpecTec.Xl.Num

abbrev Doc_comment := String
abbrev Decl_id := String
abbrev Ident := String

/-- `type hole = Hole` -/
inductive Hole where
  | Hole

inductive _Index_type where
  | Unsafe

/-- OCaml `struct_inst_l_val` (declared before the block: it does not mention `term`). -/
inductive Struct_inst_l_val where
  | Ident_SILV (id : Ident)

/-- OCaml `_numtype` (declared before the block: it does not mention `term`). -/
inductive _Numtype where
  | LeanNat (n : Nat)
  | LeanInt (i : Int)
  | LeanRat (q : Q)
  | LeanReal (r : Float)

/-- OCaml `_ident_or_hole` (declared before the block: it does not mention `term`). -/
inductive _Ident_or_hole where
  | Ident_IOH (id : Ident)

mutual

inductive Term where
  | Hole (h : Hole)
  | FunType (a b : Term)          -- this is the X -> Y type, whereas Lambda is the concrete fun x => y
  | Ident (id : Ident)
  | Type_
  | Prop_
  | ProdType (a b : Term)
  | FunApp (f : Term) (args : NonEmptyList.T Argument)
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
  | Let (let_decl : Let_decl) (body : Term)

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

inductive Struct_inst_field where
  | AssignedField (l_val : Struct_inst_l_val) (is_private : Bool) (term : Term)

inductive Argument where
  | Term (t : Term)

inductive Bracketed_binder where
  | ExplicitParam (ids : NonEmptyList.T _Ident_or_hole) (t : Term)
  | ImplicitParam (ids : NonEmptyList.T _Ident_or_hole) (t : Term)
  | InstanceParam (t : Term)                       -- [BEq X]: anonymous instance binder

inductive Tactic where
  | TacticExact (t : Term)                         -- exact <term>
  | TacticIntros (ids : List Ident)                -- intros [x y z ...]
  | TacticAssumption                               -- assumption
  | TacticFirst (seqs : List (List Tactic))        -- first | seq | seq | ...

end

/-- OCaml `_params` (after the block: `Bracketed_binder` is in it). -/
inductive _Params where
  | BracketedBinder (bb : Bracketed_binder)

/-- OCaml `decl_sig`: a type is REQUIRED. -/
abbrev Decl_sig := List _Params × Term
/-- OCaml `opt_decl_sig`. -/
abbrev Opt_decl_sig := List _Params × Option Term

structure Decl_modifier where
  comment : Option Doc_comment
  noncomputable_ : Bool
  unsafe_ : Bool

structure _Deriving where
  deriving_ : List Ident
  derive_deceq : Bool

/-- `derive_deceq` command payload (custom command of `ExtendedDeriveDecEq.lean`): `ident+`. -/
abbrev _Derive_deceq := NonEmptyList.T Ident

inductive _Def where
  | DefAsgn (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : Term)
  | DefStruct (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : List Struct_inst_field)

structure _Inductive_case where
  modifier : Decl_modifier
  id : Ident
  signature : Opt_decl_sig

structure _Inductive where
  modifier : Decl_modifier
  id : Decl_id
  signature : Opt_decl_sig
  cases : List _Inductive_case
  deriving_ : _Deriving

inductive _Abbrev where
  | AbbrevAsgn (modifier : Decl_modifier) (id : Decl_id) (signature : Opt_decl_sig) (body : Term)

inductive Struct_field where
  | StructSimpleBinder (modifier : Decl_modifier) (id : Ident) (signature : Opt_decl_sig)

structure _Structure where
  modifier : Decl_modifier
  id : Decl_id
  binders : List Bracketed_binder
  universe_ : Option Term
  constructor : Option (Decl_modifier × Ident)
  fields : List Struct_field
  deriving_ : _Deriving

structure Opaque where
  modifier : Decl_modifier
  id : Decl_id
  signature : Decl_sig
  rhs : Option Term

/-- OCaml `mutual` (two subtypes: all inductives/structures, or all defs/abbrevs). -/
inductive Mutual where
  | MutualInductiveStructure (inds : List _Inductive) (structs : List _Structure)
  | MutualDefAbbrev (defs : List _Def) (abbrevs : List _Abbrev)

structure Instance where
  modifier : Decl_modifier
  priority : Option Int          -- (priority := N), optional
  id : Option Decl_id            -- optional name
  signature : Decl_sig           -- type is REQUIRED for instance
  body : List Struct_inst_field  -- the `where` fields

structure _Theorem where
  modifier : Decl_modifier
  id : Decl_id
  signature : Decl_sig
  proof : Term

/-- NB: no modifier, so no doc comment. -/
structure Axiom where
  id : Decl_id
  signature : Decl_sig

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

abbrev _Imports := List Ident

/-- The whole generated file, imports then commands. -/
structure _Script where
  imports : _Imports
  commands : List Command

end SpecTec.Backend.Lean.Lean_ast
