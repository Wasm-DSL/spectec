/-
The IL printer of the backend, which prints IL in its failure messages: a byte-exact port of the parts of OCaml
`Il.Print` (`spectec/src/il/print.ml`) that the backend uses (namespace `SpecTec.Il.Print`), and of OCaml
`Xl.Num.to_string`, with which it prints numbers (namespace `SpecTec.Xl.Num`).
-/
import SpecTec.Backend.Lean.Util

/-! # Printing numbers (OCaml `Xl.Num.to_string`)

Port of `to_string` of `spectec/src/xl/num.ml`, the only operation of num.ml that the Lean backend needs (`Il.Print`
prints `NumE` with it, in failure messages). The types are in `SpecTec/Il/Ast.lean`. The arithmetic of num.ml (`cvt`,
`narrow`, `widen`, `abs`, `un`, `bin`, `bin_partial`, `cmp`, ...) is not ported: the Lean backend never evaluates IL
expressions.
-/

namespace SpecTec.Xl.Num
open SpecTec.Util.OCamlFloat (format_g)

/-! ## Printing -/

/-- `Nat n -> "n"`, `Int i -> "+i"` / `"-i"` (zero prints `+0`), `Rat q -> "num/den"` (always, also `3/1`, `1/0`),
`Real r -> "%.17g"`. Zarith's `Z.to_string` is `toString` on `Int`, `Z.zero` is `0`, `Z.abs i` is `(i.natAbs : Int)`. -/
def to_string : Num → String
  | .Nat n => toString (n : Int)
  | .Int i => (if i ≥ 0 then "+" else "-") ++ toString (i.natAbs : Int)
  | .Rat q => toString (Q.num q) ++ "/" ++ toString (Q.den q : Int)
  | .Real r => format_g 17 r

end SpecTec.Xl.Num

/-! # The IL printer (OCaml `Il.Print`)

Port of `spectec/src/il/print.ml` (and `print.mli`): the pretty printer of the IL (byte-exact).

The OCaml definitions that spectec-lean uses are ported (same names, same clause order): the Lean backend uses
`string_of_exp`, `string_of_arg` and `string_of_param`, in failure messages. The others (the printers of premises,
definitions, scripts, ...) are pruned (see commit 5988846b5).

Deviations (behaviour-preserving unless stated):
* `print_notes : bool ref` (global flag `--print-il-notes`) is the explicit configuration record `Config`, passed as
  first argument to every function whose output depends on it (everything that can reach an expression or a path:
  `string_of_iter` (`ListN`), types (`VarT` arguments), expressions, paths, symbols, arguments, parameters).
  Functions that cannot reach an expression do not take it (`string_of_id`, the operators, `string_of_mixop`,
  `string_of_numtyp`, `string_of_typ_name`).
* `string_of_typ_name` raises `Assert_failure ("src/il/print.ml", 73, 9)` (`assert false`) on a non-`VarT` type.
  Making every printer monadic would distort the whole file, so `string_of_typ_name : Typ → String` returns `""` on a
  non-`VarT` type (documented default); the printers use it for `DotE`/`UncaseE`/`CaseE`/`DotP` notes. Precondition:
  the note is a `VarT` (true for every value produced by the elaborator and the passes).
* OCaml's `string_of_exp_args` calls `string_of_exp` on the SAME node, so it cannot sit inside the `sizeOf`-recursive
  knot: the `CaseE` clause inside the knot uses the non-recursive wrapper `exp_args_wrap` (same string).
* `string_of_param`/`string_of_params` come after the knot (the IL AST has `Param` as a separate recursive
  component): all printers are the same functions with the same bodies as in the OCaml.
* `NumG n` prints `Printf.sprintf "0x%02X" n` for an OCaml native int; a negative `n` prints as 63-bit two's
  complement, as OCaml does (`numg`).
* `String.for_all is_alphanum` is on the UTF-8 BYTES (`is_alphanum_byte`); vacuously true on `""`.

Quirks reproduced:
* `TupE []`/`TupT []` arguments print nothing; `print_notes` wraps every expression and every path (also `RootP`),
  not types or symbols; `string_of_typ_name` of `DotP (RootP, _)` uses the root's note.
-/

namespace SpecTec.Il.Print
open SpecTec.Util
open SpecTec.Xl
open SpecTec.Il.Ast

/-! ## Configuration (OCaml: the global `print_notes : bool ref`, `--print-il-notes`) -/

structure Config where
  print_notes : Bool := false

/-! ## Helpers -/

/-- OCaml: `let concat = String.concat`. -/
def concat (sep : String) (ss : List String) : String := sep.intercalate ss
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

def string_of_mixop (mixop : Mixop) : String :=
  let s := Mixop.to_string mixop
  if all_alphanum s then s else "`" ++ s ++ "`"

def string_of_numtyp (t : Numtyp) : String := Num.string_of_typ t

/-- OCaml: `string_of_check` (both flags print nothing). -/
def string_of_check : Check → String
  | .Unchecked => ""
  | .Checked => ""

/-! ## Types: `string_of_typ_name` -/

/-- OCaml: `string_of_typ_name`. Pure version used inside the printers: `""` on a non-`VarT` type, where the OCaml
raises `Assert_failure` (see the header). -/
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

/-! ## Parameters -/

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

end SpecTec.Il.Print
