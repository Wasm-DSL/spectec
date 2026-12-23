/-
Port of `spectec/src/il/print.ml` (and `print.mli`): the pretty printer of the IL (byte-exact).

Every OCaml definition is ported (same names, same clause order). The Lean backend uses `string_of_exp`,
`string_of_arg` and `string_of_param`, in failure messages.

Deviations (behaviour-preserving unless stated):
* `print_notes : bool ref` (global flag `--print-il-notes`) is the explicit configuration record `Config`, passed as
  first argument to every function whose output depends on it (everything that can reach an expression or a path:
  `string_of_iter` (`ListN`), types (`VarT` arguments), expressions, paths, symbols, premises, arguments, parameters,
  quantifiers, typfields/typcases, definitions). Functions that cannot reach an expression do not take it
  (`string_of_id`, `string_of_atom`, the operators, `string_of_mixop`, `string_of_numtyp`, `string_of_typ_name`).
* OCaml's optional arguments `?layout` / `?suppress_pos` are defaulted parameters placed right after `cfg`:
  `string_of_deftyp cfg (layout := .H) dt`, `string_of_def cfg (suppress_pos := false) d`.
  `` [`H | `V] `` is `Layout`.
* `string_of_typ_name` raises `Assert_failure ("src/il/print.ml", 73, 9)` (`assert false`) on a non-`VarT` type.
  Making every printer monadic would distort the whole file, so:
    - `string_of_typ_name_r : Typ → Result String` is the faithful version (raises `Exn.assert_failure`); the callers
      that call `string_of_typ_name` directly (improveids, uncaseremoval, disamb) must use it;
    - `string_of_typ_name : Typ → String` returns `""` on a non-`VarT` type (documented default), and is what the
      pure printers use for `DotE`/`UncaseE`/`CaseE`/`DotP` notes. Precondition: the note is a `VarT` (true for every
      value produced by the elaborator and the passes; lemma `string_of_typ_name_eq_r`).
* `string_of_typ_args` and `string_of_exp_args` call `string_of_typ`/`string_of_exp` on the SAME node, so they cannot
  sit inside the `sizeOf`-recursive knot: `string_of_exp_args` is defined after it, and the `CaseE`/`RulePr` clause
  inside the knot uses the non-recursive wrapper `exp_args_wrap` (same string). `string_of_typ_args` is defined
  after the knot (its only users are `string_of_typcase`, `string_of_def`).
* `string_of_param`/`string_of_quant`/`string_of_params`/`string_of_quants` are before `string_of_prem` (the IL AST
  has `Param` and `Prem` as separate recursive components), and `string_of_typfield`/`typcase`/`deftyp`
  (non-recursive) come after the knots: all printers are the same functions with the same bodies as in the OCaml.
* `NumG n` prints `Printf.sprintf "0x%02X" n` for an OCaml native int; a negative `n` prints as 63-bit two's
  complement, as OCaml does (`numg`).
* `String.for_all is_alphanum` is on the UTF-8 BYTES (`is_alphanum_byte`); vacuously true on `""`.

Quirks reproduced:
* inside `rec { … }` the nested definitions are printed with `suppress_pos = false` whatever the outer flag;
* `HintD` prints `""`; `TupE []`/`TupT []` arguments print nothing; `print_notes` wraps every expression and every
  path (also `RootP`), not types, symbols or premises; `string_of_typ_name` of `DotP (RootP, _)` uses the root's note.
-/
import SpecTec.Util.Source
import SpecTec.Util.Error
import SpecTec.Util.OCaml
import SpecTec.Util.Monad
import SpecTec.Xl.Atom
import SpecTec.Xl.Bool
import SpecTec.Xl.Num
import SpecTec.Xl.NumOps
import SpecTec.Xl.Mixop
import SpecTec.Il.AstBEq

namespace SpecTec.Il.Print
open SpecTec.Util
open SpecTec.Util.Source
open SpecTec.Util.Error
open SpecTec.Xl
open SpecTec.Il.Ast

/-! ## Configuration (OCaml: the global `print_notes : bool ref`, `--print-il-notes`) -/

structure Config where
  print_notes : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- OCaml: `` [`H | `V] `` (the `?layout` argument). -/
inductive Layout where
  | H
  | V
  deriving DecidableEq, Repr, Inhabited

/-! ## Helpers -/

/-- OCaml: `let concat = String.concat`. -/
def concat (sep : String) (ss : List String) : String := sep.intercalate ss
/-- OCaml: `let prefix s f x = s ^ f x`. -/
def prefix_ (s : String) (f : α → String) (x : α) : String := s ++ f x
/-- OCaml: `let space f x = " " ^ f x ^ " "`. -/
def space (f : α → String) (x : α) : String := " " ++ f x ++ " "

/-! ## Identifiers -/

/-- OCaml: `is_alphanum` on a byte: `[0-9A-Za-z_'#]`. -/
def is_alphanum_byte (b : UInt8) : Bool :=
  let n := b.toNat
  (48 ≤ n && n ≤ 57) || (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || n == 95 || n == 39 || n == 35

/-- OCaml: `String.for_all is_alphanum s` (bytes; vacuously true on `""`). -/
def all_alphanum (s : String) : Bool := s.toUTF8.toList.all is_alphanum_byte

def string_of_id (x : Ident) : String :=
  if all_alphanum x.it then x.it else "`" ++ x.it ++ "`"

/-! ## Operators -/

def string_of_unop : Unop → String
  | .bool op => Bool.string_of_unop op
  | .num op => Num.string_of_unop op

def string_of_binop : Binop → String
  | .bool op => Bool.string_of_binop op
  | .num op => Num.string_of_binop op

def string_of_cmpop : Cmpop → String
  | .bool op => Bool.string_of_cmpop op
  | .num op => Num.string_of_cmpop op

def string_of_atom (atom : Atom) : String := Atom.to_string atom

def string_of_mixop (mixop : Mixop) : String :=
  let s := Mixop.to_string mixop
  if all_alphanum s then s else "`" ++ s ++ "`"

def string_of_numtyp (t : Numtyp) : String := Num.string_of_typ t

/-- OCaml: `string_of_check` (both flags print nothing). -/
def string_of_check : Check → String
  | .Unchecked => ""
  | .Checked => ""

/-! ## Types: `string_of_typ_name` -/

/-- OCaml: `string_of_typ_name`, faithful version: `assert false` (`src/il/print.ml`, line 73, column 9) on a
non-`VarT` type. -/
def string_of_typ_name_r (t : Typ) : Result String :=
  match t.it with
  | .VarT x _ => pure (string_of_id x)
  | _ => assert_false "src/il/print.ml:73:9"

/-- OCaml: `string_of_typ_name`. Pure version used inside the printers: `""` on a non-`VarT` type, where the OCaml
raises `Assert_failure` (see the header; `string_of_typ_name_r` is the faithful one). -/
def string_of_typ_name (t : Typ) : String :=
  match t.it with
  | .VarT x _ => string_of_id x
  | _ => ""

/-- The string of `string_of_exp_args e` given `s = string_of_exp e` (non-recursive wrapper; see the header). -/
def exp_args_wrap (it : Exp') (s : String) : String :=
  match it with
  | .TupE [] => ""
  | .TupE _ | .SubE .. | .BinE .. | .CmpE .. => s
  | _ => "(" ++ s ++ ")"

/-! ## Types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual

def string_of_iter (cfg : Config) : Iter → String
  | .Opt => "?"
  | .List => "*"
  | .List1 => "+"
  | .ListN e none => "^" ++ string_of_exp cfg e
  | .ListN e (some x) => "^(" ++ string_of_id x ++ "<" ++ string_of_exp cfg e ++ ")"
termination_by i => sizeOf i

def string_of_typ (cfg : Config) : Typ → String
  | ⟨.VarT x as1, _⟩ => string_of_id x ++ string_of_args cfg as1
  | ⟨.BoolT, _⟩ => "bool"
  | ⟨.NumT t, _⟩ => string_of_numtyp t
  | ⟨.TextT, _⟩ => "text"
  | ⟨.TupT [xt], _⟩ => "(" ++ string_of_typbind cfg xt ++ ",)"
  | ⟨.TupT xts, _⟩ => "(" ++ concat ", " (xts.map (fun xt => string_of_typbind cfg xt)) ++ ")"
  | ⟨.IterT t1 iter, _⟩ => string_of_typ cfg t1 ++ string_of_iter cfg iter
termination_by t => sizeOf t

def string_of_typbind (cfg : Config) : Ident × Typ → String
  | (x, t) =>
  match x.it with
  | "_" => string_of_typ cfg t
  | _ => string_of_id x ++ " : " ++ string_of_typ cfg t
termination_by xt => sizeOf xt

def string_of_exp (cfg : Config) : Exp → String
  | ⟨it, _, note⟩ =>
  (if cfg.print_notes then "(" else "") ++
  (match it with
  | .VarE x => string_of_id x
  | .BoolE b => Bool.to_string b
  | .NumE n => Num.to_string n
  | .TextE t => "\"" ++ OCaml.Str.escaped t ++ "\""
  | .UnE op _ e2 => string_of_unop op ++ " " ++ string_of_exp cfg e2
  | .BinE op _ e1 e2 =>
    "(" ++ string_of_exp cfg e1 ++ space string_of_binop op ++ string_of_exp cfg e2 ++ ")"
  | .CmpE op _ e1 e2 =>
    "(" ++ string_of_exp cfg e1 ++ space string_of_cmpop op ++ string_of_exp cfg e2 ++ ")"
  | .IdxE e1 e2 => string_of_exp cfg e1 ++ "[" ++ string_of_exp cfg e2 ++ "]"
  | .SliceE e1 e2 e3 =>
    string_of_exp cfg e1 ++
      "[" ++ string_of_exp cfg e2 ++ " : " ++ string_of_exp cfg e3 ++ "]"
  | .UpdE e1 p e2 =>
    string_of_exp cfg e1 ++
      "[" ++ string_of_path cfg p ++ " = " ++ string_of_exp cfg e2 ++ "]"
  | .ExtE e1 p e2 =>
    string_of_exp cfg e1 ++
      "[" ++ string_of_path cfg p ++ " =++ " ++ string_of_exp cfg e2 ++ "]"
  | .StrE efs ch =>
    string_of_check ch ++
    "{" ++ concat ", " (efs.map (fun ef => string_of_expfield cfg ef)) ++ "}"
  | .DotE e1 atom =>
    string_of_exp cfg e1 ++ "." ++
    string_of_mixop (Mixop.Mixop.Atom atom) ++ "_" ++ string_of_typ_name e1.note
  | .CompE e1 e2 => string_of_exp cfg e1 ++ " +++ " ++ string_of_exp cfg e2
  | .MemE e1 e2 => "(" ++ string_of_exp cfg e1 ++ " <- " ++ string_of_exp cfg e2 ++ ")"
  | .LenE e1 => "|" ++ string_of_exp cfg e1 ++ "|"
  | .TupE [e] => "(" ++ string_of_exp cfg e ++ ",)"
  | .TupE es => "(" ++ string_of_exps cfg ", " es ++ ")"
  | .CallE x as1 => "$" ++ string_of_id x ++ string_of_args cfg as1
  | .IterE e1 iter => string_of_exp cfg e1 ++ string_of_iterexp cfg iter
  | .ProjE e1 i => string_of_exp cfg e1 ++ "." ++ toString i
  | .UncaseE e1 op =>
    string_of_exp cfg e1 ++ "!" ++
    string_of_mixop op ++ "_" ++ string_of_typ_name e1.note
  | .OptE none => "?(" ++ string_of_exps cfg "" [] ++ ")"
  | .OptE (some e1) => "?(" ++ string_of_exp cfg e1 ++ ")"
  | .TheE e1 => "!(" ++ string_of_exp cfg e1 ++ ")"
  | .ListE es => "[" ++ string_of_exps cfg " " es ++ "]"
  | .LiftE e1 => "lift(" ++ string_of_exp cfg e1 ++ ")"
  | .CatE e1 e2 => string_of_exp cfg e1 ++ " ++ " ++ string_of_exp cfg e2
  | .CaseE op e1 ch =>
    string_of_check ch ++
    string_of_mixop op ++ "_" ++ string_of_typ_name note ++ exp_args_wrap e1.it (string_of_exp cfg e1)
  | .IfE e1 e2 e3 =>
    "(if " ++ string_of_exp cfg e1 ++ " then " ++ string_of_exp cfg e2 ++ " else " ++ string_of_exp cfg e3 ++ ")"
  | .CvtE e1 nt1 nt2 =>
    "(" ++ string_of_exp cfg e1 ++ " : " ++ string_of_numtyp nt1 ++ " <:> " ++ string_of_numtyp nt2 ++ ")"
  | .SubE e1 t1 t2 =>
    "(" ++ string_of_exp cfg e1 ++ " : " ++ string_of_typ cfg t1 ++ " <: " ++ string_of_typ cfg t2 ++ ")"
  ) ++
  (if cfg.print_notes then ")@[" ++ string_of_typ cfg note ++ "]" else "")
termination_by e => sizeOf e

def string_of_exps (cfg : Config) (sep : String) (es : List Exp) : String :=
  concat sep (es.map (fun e => string_of_exp cfg e))
termination_by sizeOf es

def string_of_expfield (cfg : Config) : Atom × Exp → String
  | (atom, e) => string_of_mixop (Mixop.Mixop.Atom atom) ++ " " ++ string_of_exp cfg e
termination_by ef => sizeOf ef

def string_of_path (cfg : Config) : Path → String
  | ⟨it, _, note⟩ =>
  (if cfg.print_notes then "(" else "") ++
  (match it with
  | .RootP => ""
  | .IdxP p1 e =>
    string_of_path cfg p1 ++ "[" ++ string_of_exp cfg e ++ "]"
  | .SliceP p1 e1 e2 =>
    string_of_path cfg p1 ++ "[" ++ string_of_exp cfg e1 ++ " : " ++ string_of_exp cfg e2 ++ "]"
  | .DotP ⟨.RootP, _, note⟩ atom =>
    string_of_mixop (Mixop.Mixop.Atom atom) ++ "_" ++ string_of_typ_name note
  | .DotP p1 atom =>
    string_of_path cfg p1 ++ "." ++
    string_of_mixop (Mixop.Mixop.Atom atom) ++ "_" ++ string_of_typ_name p1.note
  ) ++
  (if cfg.print_notes then ")@[" ++ string_of_typ cfg note ++ "]" else "")
termination_by p => sizeOf p

def string_of_iterexp (cfg : Config) : Iter × List (Ident × Exp) → String
  | (iter, xes) =>
  string_of_iter cfg iter ++ "{" ++ String.intercalate ", "
    (xes.map (fun xe => string_of_id xe.1 ++ " <- " ++ string_of_exp cfg xe.2)) ++ "}"
termination_by iterexp => sizeOf iterexp

def string_of_sym (cfg : Config) : Sym → String
  | ⟨.VarG x as1, _⟩ => string_of_id x ++ string_of_args cfg as1
  | ⟨.NumG n, _⟩ =>
    -- `Printf.sprintf "0x%02X" n` on a native int: a negative `n` prints as its 63-bit two's complement
    "0x" ++ OCaml.hex_upper_pad 2 (if n < 0 then n + (2 : Int) ^ 63 else n).toNat
  | ⟨.TextG t, _⟩ => "\"" ++ OCaml.Str.escaped t ++ "\""
  | ⟨.EpsG, _⟩ => "eps"
  | ⟨.SeqG gs, _⟩ => "{" ++ concat " " (gs.map (fun g => string_of_sym cfg g)) ++ "}"
  | ⟨.AltG gs, _⟩ => "(" ++ concat " | " (gs.map (fun g => string_of_sym cfg g)) ++ ")"
  | ⟨.RangeG g1 g2, _⟩ => "(" ++ string_of_sym cfg g1 ++ " | ... | " ++ string_of_sym cfg g2 ++ ")"
  | ⟨.IterG g1 iter, _⟩ => string_of_sym cfg g1 ++ string_of_iterexp cfg iter
  | ⟨.AttrG e g1, _⟩ => string_of_exp cfg e ++ ":" ++ string_of_sym cfg g1
termination_by g => sizeOf g

def string_of_arg (cfg : Config) : Arg → String
  | ⟨.ExpA e, _⟩ => string_of_exp cfg e
  | ⟨.TypA t, _⟩ => "syntax " ++ string_of_typ cfg t
  | ⟨.DefA x, _⟩ => "def $" ++ string_of_id x
  | ⟨.GramA g, _⟩ => "grammar " ++ string_of_sym cfg g
termination_by a => sizeOf a

def string_of_args (cfg : Config) (as_ : List Arg) : String :=
  if as_.isEmpty then "" else "(" ++ concat ", " (as_.map (fun a => string_of_arg cfg a)) ++ ")"
termination_by sizeOf as_

end

/-- OCaml: `string_of_exp_args` (after the knot; see the header). -/
def string_of_exp_args (cfg : Config) (e : Exp) : String :=
  exp_args_wrap e.it (string_of_exp cfg e)

/-- OCaml: `string_of_typ_args` (after the knot; see the header). -/
def string_of_typ_args (cfg : Config) (t : Typ) : String :=
  match t.it with
  | .TupT [] => ""
  | .TupT _ => string_of_typ cfg t
  | _ => "(" ++ string_of_typ cfg t ++ ")"

/-! ## Parameters and quantifiers -/

mutual

def string_of_param (cfg : Config) : Param → String
  | ⟨.ExpP x t, _⟩ =>
    (if string_of_id x = "_" then "" else string_of_id x ++ " : ") ++ string_of_typ cfg t
  | ⟨.TypP x, _⟩ =>
    "syntax " ++ string_of_id x
  | ⟨.DefP x ps t, _⟩ =>
    "def $" ++ string_of_id x ++ string_of_params cfg ps ++ " : " ++ string_of_typ cfg t
  | ⟨.GramP x ps t, _⟩ =>
    "grammar " ++ string_of_id x ++ string_of_params cfg ps ++ " : " ++ string_of_typ cfg t
termination_by p => sizeOf p

def string_of_params (cfg : Config) (ps : List Param) : String :=
  if ps.isEmpty then "" else "(" ++ concat ", " (ps.map (fun p => string_of_param cfg p)) ++ ")"
termination_by sizeOf ps

end

/-- OCaml: `string_of_quant q = string_of_param q`. -/
def string_of_quant (cfg : Config) (q : Quant) : String := string_of_param cfg q

def string_of_quants (cfg : Config) (ps : List Quant) : String :=
  if ps.isEmpty then "" else "{" ++ concat ", " (ps.map (fun q => string_of_quant cfg q)) ++ "}"

/-! ## Premises -/

def string_of_prem (cfg : Config) : Prem → String
  | ⟨.RulePr x as1 mixop e, _⟩ =>
    string_of_id x ++ string_of_args cfg as1 ++ ": " ++
    string_of_mixop mixop ++ string_of_exp_args cfg e
  | ⟨.IfPr e, _⟩ => "if " ++ string_of_exp cfg e
  | ⟨.LetPr qs e1 e2, _⟩ =>
    "let" ++ string_of_quants cfg qs ++ " " ++
    string_of_exp cfg e1 ++ " = " ++ string_of_exp cfg e2
  | ⟨.ElsePr, _⟩ => "otherwise"
  | ⟨.IterPr prem' iter, _⟩ =>
    let s := string_of_prem cfg prem'
    match prem' with
    | ⟨.IterPr _ _, _⟩ => s ++ string_of_iterexp cfg iter
    | _ => "(" ++ s ++ ")" ++ string_of_iterexp cfg iter
  | ⟨.NegPr prem', _⟩ => "~ " ++ string_of_prem cfg prem'
termination_by p => sizeOf p

/-! ## Type definitions -/

def string_of_typfield (cfg : Config) (layout : Layout := .H) : Typfield → String
  | (atom, (t, qs, prems), _hints) =>
  string_of_mixop (Mixop.Mixop.Atom atom) ++ " " ++ string_of_typ cfg t ++
  if prems.isEmpty then "" else
  if layout = .H then " -- .." else
  (if qs.isEmpty then "" else " " ++ string_of_quants cfg qs) ++
  concat "" (prems.map (prefix_ "\n    -- " (string_of_prem cfg)))

def string_of_typcase (cfg : Config) (layout : Layout := .H) : Typcase → String
  | (op, (t, qs, prems), _hints) =>
  string_of_mixop op ++ string_of_typ_args cfg t ++
  if prems.isEmpty then "" else
  if layout = .H then " -- .." else
  (if qs.isEmpty then "" else " " ++ string_of_quants cfg qs) ++
  concat "" (prems.map (prefix_ "\n    -- " (string_of_prem cfg)))

def string_of_deftyp (cfg : Config) (layout : Layout := .H) (dt : Deftyp) : String :=
  match dt.it with
  | .AliasT t => string_of_typ cfg t
  | .StructT tfs =>
    if layout = .H then
      "{" ++ concat ", " (tfs.map (string_of_typfield cfg layout)) ++ "}"
    else
      "\n{\n  " ++ concat ",\n  " (tfs.map (string_of_typfield cfg layout)) ++ "\n}"
  | .VariantT tcs =>
    if layout = .H then
      "| " ++ concat " | " (tcs.map (string_of_typcase cfg layout))
    else
      "\n  | " ++ concat "\n  | " (tcs.map (string_of_typcase cfg layout))

/-! ## Definitions -/

def region_comment (suppress_pos : Bool := false) (indent : String) (at_ : Region) : String :=
  if at_ == no_region then "" else
  let s := if suppress_pos then at_.left.file else string_of_region at_
  indent ++ ";; " ++ s ++ "\n"

def string_of_inst (cfg : Config) (suppress_pos : Bool := false) (x : Ident) (inst : Inst) : String :=
  match inst.it with
  | .InstD qs as_ dt =>
    "\n" ++ region_comment suppress_pos "  " inst.at_ ++
    "  syntax " ++ string_of_id x ++ string_of_quants cfg qs ++ string_of_args cfg as_ ++ " = " ++
      string_of_deftyp cfg .V dt ++ "\n"

def string_of_rule (cfg : Config) (suppress_pos : Bool := false) (rule : Rule) : String :=
  match rule.it with
  | .RuleD x qs mixop e prems =>
    let x' := if x.it = "" then "_" else string_of_id x
    "\n" ++ region_comment suppress_pos "  " rule.at_ ++
    "  rule " ++ x' ++ string_of_quants cfg qs ++ ":\n    " ++
      string_of_mixop mixop ++ string_of_exp_args cfg e ++
      concat "" (prems.map (prefix_ "\n    -- " (string_of_prem cfg)))

def string_of_clause (cfg : Config) (suppress_pos : Bool := false) (x : Ident) (clause : Clause) : String :=
  match clause.it with
  | .DefD qs as_ e prems =>
    "\n" ++ region_comment suppress_pos "  " clause.at_ ++
    "  def $" ++ string_of_id x ++ string_of_quants cfg qs ++ string_of_args cfg as_ ++ " = " ++
      string_of_exp cfg e ++
      concat "" (prems.map (prefix_ "\n    -- " (string_of_prem cfg)))

def string_of_prod (cfg : Config) (suppress_pos : Bool := false) (prod : Prod) : String :=
  match prod.it with
  | .ProdD qs g e prems =>
    "\n" ++ region_comment suppress_pos "  " prod.at_ ++
    "  prod" ++ string_of_quants cfg qs ++ " " ++ string_of_sym cfg g ++ " => " ++
      string_of_exp cfg e ++
      concat "" (prems.map (prefix_ "\n    -- " (string_of_prem cfg)))

def string_of_def (cfg : Config) (suppress_pos : Bool := false) : Def → String
  | ⟨d, at_⟩ =>
  let pre := "\n" ++ region_comment suppress_pos "" at_
  match d with
  | .TypD x _ps [⟨.InstD qs as_ dt, _⟩] =>
    pre ++ "syntax " ++ string_of_id x ++ string_of_quants cfg qs ++ string_of_args cfg as_ ++ " = " ++
      string_of_deftyp cfg .V dt ++ "\n"
  | .TypD x ps insts =>
    pre ++ "syntax " ++ string_of_id x ++ string_of_params cfg ps ++
     concat "\n" (insts.map (string_of_inst cfg suppress_pos x)) ++ "\n"
  | .RelD x ps mixop t rules =>
    pre ++ "relation " ++ string_of_id x ++ string_of_params cfg ps ++ ": " ++
    string_of_mixop mixop ++ string_of_typ_args cfg t ++
      concat "\n" (rules.map (string_of_rule cfg suppress_pos)) ++ "\n"
  | .DecD x ps t clauses =>
    pre ++ "def $" ++ string_of_id x ++ string_of_params cfg ps ++ " : " ++ string_of_typ cfg t ++
      concat "" (clauses.map (string_of_clause cfg suppress_pos x)) ++ "\n"
  | .GramD x ps t prods =>
    pre ++ "grammar " ++ string_of_id x ++ string_of_params cfg ps ++ " : " ++ string_of_typ cfg t ++
      concat "" (prods.map (string_of_prod cfg suppress_pos)) ++ "\n"
  | .RecD ds =>
    -- QUIRK: the nested definitions are printed with the default `suppress_pos = false`
    pre ++ "rec {\n" ++ concat "" (ds.map (fun d => string_of_def cfg false d)) ++ "}" ++ "\n"
  | .HintD _ =>
    ""
termination_by d => sizeOf d

/-! ## Scripts -/

def string_of_script (cfg : Config) (suppress_pos : Bool := false) (ds : Script) : String :=
  concat "" (ds.map (string_of_def cfg suppress_pos))

/-! ## Sanity lemmas (no OCaml counterpart) -/

theorem string_of_typ_name_eq_r (t : Typ) (s : String) (h : string_of_typ_name_r t = .ok s) :
    string_of_typ_name t = s := by
  unfold string_of_typ_name_r at h
  unfold string_of_typ_name
  split at h <;> simp_all [assert_false, throw, throwThe, MonadExceptOf.throw, Except.pure, pure]

theorem string_of_typ_name_var (x : Ident) (as_ : List Arg) (r : Region) :
    string_of_typ_name ⟨.VarT x as_, r⟩ = string_of_id x := rfl

theorem string_of_typ_name_r_var (x : Ident) (as_ : List Arg) (r : Region) :
    string_of_typ_name_r ⟨.VarT x as_, r⟩ = .ok (string_of_id x) := rfl

theorem string_of_typ_name_r_not_var (t : Typ) (h : ∀ x as_, t.it ≠ .VarT x as_) :
    ∃ loc, string_of_typ_name_r t = .error (.assert_failure loc) := by
  unfold string_of_typ_name_r
  split
  · rename_i x as_ hx; exact absurd hx (h x as_)
  · exact ⟨_, rfl⟩

theorem region_comment_no_region (sp : Bool) (indent : String) : region_comment sp indent no_region = "" := by
  simp [region_comment]

theorem string_of_def_HintD (cfg : Config) (sp : Bool) (h : Hintdef) (r : Region) :
    string_of_def cfg sp ⟨.HintD h, r⟩ = "" := by
  simp [string_of_def]

theorem string_of_script_nil (cfg : Config) (sp : Bool) : string_of_script cfg sp [] = "" := rfl

theorem string_of_script_cons (cfg : Config) (sp : Bool) (d : Def) (ds : Script) :
    string_of_script cfg sp (d :: ds) = string_of_def cfg sp d ++ string_of_script cfg sp ds := by
  cases ds <;> simp [string_of_script, concat, String.intercalate_nil, String.intercalate_singleton,
    String.intercalate_cons_cons]

/-- the empty tuple as argument prints nothing, whatever `print_notes` is. -/
theorem string_of_exp_args_nil (cfg : Config) (r : Region) (t : Typ) :
    string_of_exp_args cfg ⟨.TupE [], r, t⟩ = "" := rfl

/-- the rec-group quirk: the definitions inside `rec { … }` are printed with `suppress_pos = false` whatever the
outer flag is (only the group's own region comment sees it). -/
theorem string_of_def_RecD (cfg : Config) (sp : Bool) (ds : List Def) (r : Region) :
    string_of_def cfg sp ⟨.RecD ds, r⟩ =
      "\n" ++ region_comment sp "" r ++ "rec {\n" ++ concat "" (ds.map (fun d => string_of_def cfg false d)) ++
        "}" ++ "\n" := by
  rw [string_of_def]

/-- the printed expression never depends on the expression's own region. -/
theorem string_of_exp_region_irrel (cfg : Config) (it : Exp') (r1 r2 : Region) (t : Typ) :
    string_of_exp cfg ⟨it, r1, t⟩ = string_of_exp cfg ⟨it, r2, t⟩ := by
  rw [string_of_exp.eq_def cfg ⟨it, r1, t⟩, string_of_exp.eq_def cfg ⟨it, r2, t⟩]

theorem all_alphanum_empty : all_alphanum "" = true := by simp [all_alphanum]

theorem string_of_id_empty : string_of_id ⟨"", no_region⟩ = "" := by simp [string_of_id, all_alphanum]

end SpecTec.Il.Print
