(*
  JSON serialization of the final IL, the input of the Lean backend (the Lake project in this directory, executable
  spectec-lean). `spectec --lean` writes it to a temporary file and runs spectec-lean on it;
  `spectec --lean-il-json` runs the same passes and writes it instead.

  The normative description of the format is the module doc of SpecTec/Il/Json.lean (the
  reader). In short, the reader uses Lean's *derived* `FromJson` instances on the Lean copy of
  the IL (SpecTec/Il/Ast.lean), so for most nodes:

  - a constructor without arguments is the string "C";
  - a constructor with arguments is {"C": {"<name>": value, ...}}, where <name> is the name of the
    argument in the Lean declaration (so the argument names below must match the Lean ones);
    `Mixop.Arg ()` is {"Arg": {"x": null}} (its Lean argument is `x : Unit`);
  - a Lean structure is an object with one key per field;
  - a pair (a, b) is [a, b]; an OCaml triple (a, b, c) is Lean's right-nested pair [a, [b, c]];
  - an option is null or the value; a list is an array.

  The recursive phrase types (typ, exp, path, sym, arg, param, prem, def) are single-constructor
  inductives in Lean, so they use the derived format: {"mk": {"it": .., "at_": .., "note": ..}}.
  A hint expression (an EL expression in OCaml) is written as the derived Lean `HintExp`:
  {"BoolE": {"b": bool}} | {"Other": {"s": "<El.Print of the expression>"}} (the Lean backend
  only ever asks whether a hint expression is `BoolE true`).

  Hand-written formats (hand-written instances in Json.lean):
  - region:       [file, line, column, line, column] when both ends are in the same file,
                  [file, line, column, file, line, column] otherwise;
  - phrase:       [it, region]           (Lean `Phrase`: ids, deftyp, inst, rule, clause, prod, hintdef)
  - atom:         [atom', region, [def, case]]    (Lean `NotePhrase`, the note is the atom info)
  - num:          {"Nat": n} | {"Int": i} | {"Rat": [num, den]} | {"Real": "<16 hex digits of the IEEE bits>"}

  The top level is {"format": .., "print_il_notes": bool, "hint_ids": {..}, "script": [def, ...]}.
  "print_il_notes" is the --print-il-notes setting of this run (it changes the text of some
  failure messages of the backend). "hint_ids" carries the hint-id strings that the backend tests
  for, so that the Lean side can check that its copies of these constants agree with the OCaml ones.

  Limits of the JSON route (reported as "<region>: IL JSON error: ...", exit code 1; the region is
  that of the text literal, grammar text symbol or real literal, and empty for any other string):
  - every string of the IL must be valid UTF-8 (JSON cannot carry other bytes);
  - a real that is a NaN must have the canonical bits 7ff8000000000000: Lean's `Float.ofBits` reads
    every NaN as that one, so the sign of OCaml's `-nan` (and any payload) would be lost.

  Maintenance:
  - FORMAT VERSION: bump `format_version` (here and in Json.lean) whenever the output changes for
    an unchanged IL, and whenever SpecTec/Il/Ast.lean renames a constructor or an argument.
  - Json.lean decodes this with derived `FromJson`, so every new constructor in il/ast.ml,
    xl/atom.ml or xl/mixop.ml needs (1) a case here (the matches below are exhaustive on purpose,
    so that a new constructor is a compile error) and (2) the same change in SpecTec/Il/Ast.lean.
*)

open Util.Source
open Il.Ast
open Xl

let format_version = "spectec-il-json-2"

(* Output buffer and JSON building blocks *)

type out = Buffer.t

let str (b : out) (s : string) =
  if not (String.is_valid_utf_8 s) then
    Util.Error.error no_region "IL JSON" ("string is not valid UTF-8, which JSON cannot carry: \"" ^ String.escaped s ^ "\"");
  Buffer.add_char b '"';
  String.iter (fun c ->
    match c with
    | '"' -> Buffer.add_string b "\\\""
    | '\\' -> Buffer.add_string b "\\\\"
    | '\n' -> Buffer.add_string b "\\n"
    | '\r' -> Buffer.add_string b "\\r"
    | '\t' -> Buffer.add_string b "\\t"
    | '\b' -> Buffer.add_string b "\\b"
    | '\012' -> Buffer.add_string b "\\f"
    | c when Char.code c < 0x20 || c = '\127' -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char b c
  ) s;
  Buffer.add_char b '"'

let int (b : out) (i : int) = Buffer.add_string b (string_of_int i)
let bool (b : out) (x : bool) = Buffer.add_string b (if x then "true" else "false")
let null (b : out) = Buffer.add_string b "null"

let list (f : out -> 'a -> unit) (b : out) (xs : 'a list) =
  Buffer.add_char b '[';
  List.iteri (fun i x -> if i > 0 then Buffer.add_char b ','; f b x) xs;
  Buffer.add_char b ']'

let opt (f : out -> 'a -> unit) (b : out) (xo : 'a option) =
  match xo with
  | None -> null b
  | Some x -> f b x

let pair (f : out -> 'a -> unit) (g : out -> 'b -> unit) (b : out) ((x, y) : 'a * 'b) =
  Buffer.add_char b '['; f b x; Buffer.add_char b ','; g b y; Buffer.add_char b ']'

(* An object: a list of (key, writer) fields. *)
let obj (b : out) (fields : (string * (out -> unit)) list) =
  Buffer.add_char b '{';
  List.iteri (fun i (k, w) ->
    if i > 0 then Buffer.add_char b ',';
    str b k; Buffer.add_char b ':'; w b
  ) fields;
  Buffer.add_char b '}'

(* A constructor without arguments: "C". *)
let con0 (b : out) (c : string) = str b c

(* A constructor with named arguments: {"C": {"x": .., ...}}. *)
let con (b : out) (c : string) (fields : (string * (out -> unit)) list) =
  obj b [c, fun b -> obj b fields]

(* Shorthand to turn a writer and a value into a field writer. *)
let ( @: ) f x = fun b -> f b x


(* Leaf types *)

let region (b : out) (r : region) =
  let l = r.left and rt = r.right in
  Buffer.add_char b '[';
  str b l.file; Buffer.add_char b ','; int b l.line; Buffer.add_char b ','; int b l.column; Buffer.add_char b ',';
  if rt.file <> l.file then (str b rt.file; Buffer.add_char b ',');
  int b rt.line; Buffer.add_char b ','; int b rt.column;
  Buffer.add_char b ']'

(* Non-recursive phrase: [it, region] *)
let phrase (f : out -> 'a -> unit) (b : out) (p : 'a phrase) =
  Buffer.add_char b '['; f b p.it; Buffer.add_char b ','; region b p.at; Buffer.add_char b ']'

let id (b : out) (x : id) = phrase str b x

let atom' (b : out) (a : Atom.atom') =
  let open Atom in
  match a with
  | Atom s -> con b "Atom" ["id", str @: s]
  | Infinity -> con0 b "Infinity"
  | Bot -> con0 b "Bot"
  | Top -> con0 b "Top"
  | Dot -> con0 b "Dot"
  | Dot2 -> con0 b "Dot2"
  | Dot3 -> con0 b "Dot3"
  | Semicolon -> con0 b "Semicolon"
  | Slash -> con0 b "Slash"
  | Backslash -> con0 b "Backslash"
  | Not -> con0 b "Not"
  | And -> con0 b "And"
  | Or -> con0 b "Or"
  | Mem -> con0 b "Mem"
  | NotMem -> con0 b "NotMem"
  | Arrow -> con0 b "Arrow"
  | Arrow2 -> con0 b "Arrow2"
  | ArrowSub -> con0 b "ArrowSub"
  | Arrow2Sub -> con0 b "Arrow2Sub"
  | Colon -> con0 b "Colon"
  | ColonSub -> con0 b "ColonSub"
  | Sub -> con0 b "Sub"
  | Sup -> con0 b "Sup"
  | Assign -> con0 b "Assign"
  | Equal -> con0 b "Equal"
  | EqualSub -> con0 b "EqualSub"
  | NotEqual -> con0 b "NotEqual"
  | Less -> con0 b "Less"
  | Greater -> con0 b "Greater"
  | LessEqual -> con0 b "LessEqual"
  | GreaterEqual -> con0 b "GreaterEqual"
  | Equiv -> con0 b "Equiv"
  | EquivSub -> con0 b "EquivSub"
  | Approx -> con0 b "Approx"
  | ApproxSub -> con0 b "ApproxSub"
  | Sim -> con0 b "Sim"
  | SimSub -> con0 b "SimSub"
  | SqArrow -> con0 b "SqArrow"
  | SqArrowSub -> con0 b "SqArrowSub"
  | SqArrowStar -> con0 b "SqArrowStar"
  | SqArrowStarSub -> con0 b "SqArrowStarSub"
  | Prec -> con0 b "Prec"
  | Succ -> con0 b "Succ"
  | PrecSub -> con0 b "PrecSub"
  | SuccSub -> con0 b "SuccSub"
  | Turnstile -> con0 b "Turnstile"
  | TurnstileSub -> con0 b "TurnstileSub"
  | Tilesturn -> con0 b "Tilesturn"
  | TilesturnSub -> con0 b "TilesturnSub"
  | Quest -> con0 b "Quest"
  | Star -> con0 b "Star"
  | Iter -> con0 b "Iter"
  | Plus -> con0 b "Plus"
  | Minus -> con0 b "Minus"
  | PlusMinus -> con0 b "PlusMinus"
  | MinusPlus -> con0 b "MinusPlus"
  | Times -> con0 b "Times"
  | Comma -> con0 b "Comma"
  | Cat -> con0 b "Cat"
  | Bar -> con0 b "Bar"
  | BigAnd -> con0 b "BigAnd"
  | BigOr -> con0 b "BigOr"
  | BigForall -> con0 b "BigForall"
  | BigExists -> con0 b "BigExists"
  | BigAdd -> con0 b "BigAdd"
  | BigMul -> con0 b "BigMul"
  | BigCat -> con0 b "BigCat"
  | LParen -> con0 b "LParen"
  | RParen -> con0 b "RParen"
  | LBrack -> con0 b "LBrack"
  | RBrack -> con0 b "RBrack"
  | LBrace -> con0 b "LBrace"
  | RBrace -> con0 b "RBrace"

(* Atom: [atom', region, [def, case]] *)
let atom (b : out) (a : atom) =
  Buffer.add_char b '[';
  atom' b a.it; Buffer.add_char b ',';
  region b a.at; Buffer.add_char b ',';
  Buffer.add_char b '['; str b a.note.Atom.def; Buffer.add_char b ','; str b a.note.Atom.case; Buffer.add_char b ']';
  Buffer.add_char b ']'

let rec mixop (b : out) (m : mixop) =
  match m with
  | Mixop.Arg () -> con b "Arg" ["x", null]
  | Mixop.Atom a -> con b "Atom" ["atom", atom @: a]
  | Mixop.Brack (l, m1, r) -> con b "Brack" ["l", atom @: l; "mixop", mixop @: m1; "r", atom @: r]
  | Mixop.Infix (m1, a, m2) -> con b "Infix" ["mixop1", mixop @: m1; "atom", atom @: a; "mixop2", mixop @: m2]
  | Mixop.Seq ms -> con b "Seq" ["mixops", list mixop @: ms]

(* The only NaN the Lean reader keeps (Lean's Float.ofBits canonicalizes every NaN to it); `exp`
   rejects a real literal that is another NaN. *)
let canonical_nan_bits = 0x7ff8000000000000L

let num (b : out) (n : num) =
  match n with
  | `Nat n -> obj b ["Nat", fun b -> Buffer.add_string b (Z.to_string n)]
  | `Int i -> obj b ["Int", fun b -> Buffer.add_string b (Z.to_string i)]
  | `Rat q -> obj b ["Rat", fun b ->
      Buffer.add_char b '[';
      Buffer.add_string b (Z.to_string (Q.num q)); Buffer.add_char b ',';
      Buffer.add_string b (Z.to_string (Q.den q));
      Buffer.add_char b ']']
  | `Real r -> obj b ["Real", fun b -> str b (Printf.sprintf "%016Lx" (Int64.bits_of_float r))]

let numtyp (b : out) (t : numtyp) =
  match t with
  | `NatT -> con0 b "NatT"
  | `IntT -> con0 b "IntT"
  | `RatT -> con0 b "RatT"
  | `RealT -> con0 b "RealT"

let optyp (b : out) (t : optyp) =
  match t with
  | `BoolT -> con b "bool" ["t", fun b -> con0 b "BoolT"]
  | #Num.typ as t -> con b "num" ["t", numtyp @: t]

let unop (b : out) (op : unop) =
  match op with
  | `NotOp -> con b "bool" ["op", fun b -> con0 b "NotOp"]
  | `PlusOp -> con b "num" ["op", fun b -> con0 b "PlusOp"]
  | `MinusOp -> con b "num" ["op", fun b -> con0 b "MinusOp"]

let binop (b : out) (op : binop) =
  let bo c = con b "bool" ["op", fun b -> con0 b c] in
  let no c = con b "num" ["op", fun b -> con0 b c] in
  match op with
  | `AndOp -> bo "AndOp"
  | `OrOp -> bo "OrOp"
  | `ImplOp -> bo "ImplOp"
  | `EquivOp -> bo "EquivOp"
  | `AddOp -> no "AddOp"
  | `SubOp -> no "SubOp"
  | `MulOp -> no "MulOp"
  | `DivOp -> no "DivOp"
  | `ModOp -> no "ModOp"
  | `PowOp -> no "PowOp"

let cmpop (b : out) (op : cmpop) =
  let bo c = con b "bool" ["op", fun b -> con0 b c] in
  let no c = con b "num" ["op", fun b -> con0 b c] in
  match op with
  | `EqOp -> bo "EqOp"
  | `NeOp -> bo "NeOp"
  | `LtOp -> no "LtOp"
  | `GtOp -> no "GtOp"
  | `LeOp -> no "LeOp"
  | `GeOp -> no "GeOp"

let check (b : out) (c : check) =
  match c with
  | Unchecked -> con0 b "Unchecked"
  | Checked -> con0 b "Checked"

let hint (b : out) (h : hint) =
  let hintexp b (e : El.Ast.exp) =
    match e.it with
    | El.Ast.BoolE x -> con b "BoolE" ["b", bool @: x]
    | _ -> con b "Other" ["s", str @: El.Print.string_of_exp e]
  in
  obj b ["hintid", id @: h.hintid; "hintexp", hintexp @: h.hintexp]


(* Recursive phrase types: {"mk": {"it": .., "at_": .., ("note": ..)}} *)

let mk (b : out) (it : out -> unit) (at : region) =
  con b "mk" ["it", it; "at_", region @: at]

let mk_note (b : out) (it : out -> unit) (at : region) (note : out -> unit) =
  con b "mk" ["it", it; "at_", region @: at; "note", note]


(* Iteration, types, expressions, paths, grammar symbols, arguments *)

let rec iter (b : out) (it : iter) =
  match it with
  | Opt -> con0 b "Opt"
  | List -> con0 b "List"
  | List1 -> con0 b "List1"
  | ListN (e, ido) -> con b "ListN" ["e", exp @: e; "id", opt id @: ido]

and typ (b : out) (t : typ) = mk b (typ' @: t.it) t.at

and typ' (b : out) (t : typ') =
  match t with
  | VarT (x, args) -> con b "VarT" ["id", id @: x; "args", list arg @: args]
  | BoolT -> con0 b "BoolT"
  | NumT nt -> con b "NumT" ["t", numtyp @: nt]
  | TextT -> con0 b "TextT"
  | TupT ets -> con b "TupT" ["ets", list (pair id typ) @: ets]
  | IterT (t1, it) -> con b "IterT" ["t", typ @: t1; "iter", iter @: it]

and exp (b : out) (e : exp) =
  (match e.it with
  | TextE s when not (String.is_valid_utf_8 s) ->
    Util.Error.error e.at "IL JSON" ("text literal is not valid UTF-8, which JSON cannot carry: \"" ^ String.escaped s ^ "\"")
  | NumE (`Real r) when Float.is_nan r && Int64.bits_of_float r <> canonical_nan_bits ->
    Util.Error.error e.at "IL JSON" (Printf.sprintf
      "real literal is a NaN with the bits %016Lx, which the Lean reader cannot keep (it reads every NaN as %016Lx)"
      (Int64.bits_of_float r) canonical_nan_bits)
  | _ -> ());
  mk_note b (exp' @: e.it) e.at (typ @: e.note)

and exp' (b : out) (e : exp') =
  match e with
  | VarE x -> con b "VarE" ["id", id @: x]
  | BoolE x -> con b "BoolE" ["b", bool @: x]
  | NumE n -> con b "NumE" ["n", num @: n]
  | TextE s -> con b "TextE" ["t", str @: s]
  | UnE (op, ot, e1) -> con b "UnE" ["op", unop @: op; "t", optyp @: ot; "e", exp @: e1]
  | BinE (op, ot, e1, e2) -> con b "BinE" ["op", binop @: op; "t", optyp @: ot; "e1", exp @: e1; "e2", exp @: e2]
  | CmpE (op, ot, e1, e2) -> con b "CmpE" ["op", cmpop @: op; "t", optyp @: ot; "e1", exp @: e1; "e2", exp @: e2]
  | TupE es -> con b "TupE" ["es", list exp @: es]
  | ProjE (e1, i) -> con b "ProjE" ["e", exp @: e1; "i", int @: i]
  | CaseE (op, e1, c) -> con b "CaseE" ["op", mixop @: op; "e", exp @: e1; "c", check @: c]
  | UncaseE (e1, op) -> con b "UncaseE" ["e", exp @: e1; "op", mixop @: op]
  | OptE eo -> con b "OptE" ["eo", opt exp @: eo]
  | TheE e1 -> con b "TheE" ["e", exp @: e1]
  | StrE (efs, c) -> con b "StrE" ["efs", list (pair atom exp) @: efs; "c", check @: c]
  | DotE (e1, a) -> con b "DotE" ["e", exp @: e1; "atom", atom @: a]
  | CompE (e1, e2) -> con b "CompE" ["e1", exp @: e1; "e2", exp @: e2]
  | ListE es -> con b "ListE" ["es", list exp @: es]
  | LiftE e1 -> con b "LiftE" ["e", exp @: e1]
  | MemE (e1, e2) -> con b "MemE" ["e1", exp @: e1; "e2", exp @: e2]
  | LenE e1 -> con b "LenE" ["e", exp @: e1]
  | CatE (e1, e2) -> con b "CatE" ["e1", exp @: e1; "e2", exp @: e2]
  | IdxE (e1, e2) -> con b "IdxE" ["e1", exp @: e1; "e2", exp @: e2]
  | SliceE (e1, e2, e3) -> con b "SliceE" ["e1", exp @: e1; "e2", exp @: e2; "e3", exp @: e3]
  | UpdE (e1, p, e2) -> con b "UpdE" ["e1", exp @: e1; "p", path @: p; "e2", exp @: e2]
  | ExtE (e1, p, e2) -> con b "ExtE" ["e1", exp @: e1; "p", path @: p; "e2", exp @: e2]
  | IfE (e1, e2, e3) -> con b "IfE" ["e1", exp @: e1; "e2", exp @: e2; "e3", exp @: e3]
  | CallE (x, args) -> con b "CallE" ["id", id @: x; "args", list arg @: args]
  | IterE (e1, ie) -> con b "IterE" ["e", exp @: e1; "iterexp", iterexp @: ie]
  | CvtE (e1, t1, t2) -> con b "CvtE" ["e", exp @: e1; "t1", numtyp @: t1; "t2", numtyp @: t2]
  | SubE (e1, t1, t2) -> con b "SubE" ["e", exp @: e1; "t1", typ @: t1; "t2", typ @: t2]

and iterexp (b : out) (ie : iterexp) = pair iter (list (pair id exp)) b ie

and path (b : out) (p : path) = mk_note b (path' @: p.it) p.at (typ @: p.note)

and path' (b : out) (p : path') =
  match p with
  | RootP -> con0 b "RootP"
  | IdxP (p1, e) -> con b "IdxP" ["p", path @: p1; "e", exp @: e]
  | SliceP (p1, e1, e2) -> con b "SliceP" ["p", path @: p1; "e1", exp @: e1; "e2", exp @: e2]
  | DotP (p1, a) -> con b "DotP" ["p", path @: p1; "atom", atom @: a]

and sym (b : out) (g : sym) =
  (match g.it with
  | TextG s when not (String.is_valid_utf_8 s) ->
    Util.Error.error g.at "IL JSON" ("text symbol is not valid UTF-8, which JSON cannot carry: \"" ^ String.escaped s ^ "\"")
  | _ -> ());
  mk b (sym' @: g.it) g.at

and sym' (b : out) (g : sym') =
  match g with
  | VarG (x, args) -> con b "VarG" ["id", id @: x; "args", list arg @: args]
  | NumG n -> con b "NumG" ["n", int @: n]
  | TextG s -> con b "TextG" ["s", str @: s]
  | EpsG -> con0 b "EpsG"
  | SeqG gs -> con b "SeqG" ["gs", list sym @: gs]
  | AltG gs -> con b "AltG" ["gs", list sym @: gs]
  | RangeG (g1, g2) -> con b "RangeG" ["g1", sym @: g1; "g2", sym @: g2]
  | IterG (g1, ie) -> con b "IterG" ["g", sym @: g1; "iterexp", iterexp @: ie]
  | AttrG (e, g1) -> con b "AttrG" ["e", exp @: e; "g", sym @: g1]

and arg (b : out) (a : arg) = mk b (arg' @: a.it) a.at

and arg' (b : out) (a : arg') =
  match a with
  | ExpA e -> con b "ExpA" ["e", exp @: e]
  | TypA t -> con b "TypA" ["t", typ @: t]
  | DefA x -> con b "DefA" ["id", id @: x]
  | GramA g -> con b "GramA" ["g", sym @: g]


(* Parameters / quantifiers *)

let rec param (b : out) (p : param) = mk b (param' @: p.it) p.at

and param' (b : out) (p : param') =
  match p with
  | ExpP (x, t) -> con b "ExpP" ["id", id @: x; "t", typ @: t]
  | TypP x -> con b "TypP" ["id", id @: x]
  | DefP (x, ps, t) -> con b "DefP" ["id", id @: x; "ps", list param @: ps; "t", typ @: t]
  | GramP (x, ps, t) -> con b "GramP" ["id", id @: x; "ps", list param @: ps; "t", typ @: t]

let quant = param


(* Premises *)

let rec prem (b : out) (pr : prem) = mk b (prem' @: pr.it) pr.at

and prem' (b : out) (pr : prem') =
  match pr with
  | RulePr (x, args, op, e) -> con b "RulePr" ["id", id @: x; "args", list arg @: args; "op", mixop @: op; "e", exp @: e]
  | IfPr e -> con b "IfPr" ["e", exp @: e]
  | LetPr (qs, e1, e2) -> con b "LetPr" ["qs", list quant @: qs; "e1", exp @: e1; "e2", exp @: e2]
  | ElsePr -> con0 b "ElsePr"
  | IterPr (pr1, ie) -> con b "IterPr" ["pr", prem @: pr1; "iterexp", iterexp @: ie]
  | NegPr pr1 -> con b "NegPr" ["pr", prem @: pr1]


(* Type definitions *)

(* OCaml (typ * quant list * prem list) is Lean's Typ × (List Quant × List Prem): [t, [qs, prems]] *)
let typ_quants_prems (b : out) ((t, qs, prems) : typ * quant list * prem list) =
  pair typ (pair (list quant) (list prem)) b (t, (qs, prems))

(* OCaml (x * y * z) is Lean's X × (Y × Z): [x, [y, z]] *)
let typfield (b : out) ((a, tqp, hints) : typfield) =
  pair atom (pair typ_quants_prems (list hint)) b (a, (tqp, hints))

let typcase (b : out) ((op, tqp, hints) : typcase) =
  pair mixop (pair typ_quants_prems (list hint)) b (op, (tqp, hints))

let deftyp' (b : out) (dt : deftyp') =
  match dt with
  | AliasT t -> con b "AliasT" ["t", typ @: t]
  | StructT tfs -> con b "StructT" ["tfs", list typfield @: tfs]
  | VariantT tcs -> con b "VariantT" ["tcs", list typcase @: tcs]

let deftyp (b : out) (dt : deftyp) = phrase deftyp' b dt


(* Definitions *)

let inst (b : out) (i : inst) =
  phrase (fun b (InstD (qs, args, dt)) ->
    con b "InstD" ["qs", list quant @: qs; "args", list arg @: args; "dt", deftyp @: dt]
  ) b i

let rule (b : out) (r : rule) =
  phrase (fun b (RuleD (x, qs, op, e, prems)) ->
    con b "RuleD" ["id", id @: x; "qs", list quant @: qs; "op", mixop @: op; "e", exp @: e; "prems", list prem @: prems]
  ) b r

let clause (b : out) (c : clause) =
  phrase (fun b (DefD (qs, args, e, prems)) ->
    con b "DefD" ["qs", list quant @: qs; "args", list arg @: args; "e", exp @: e; "prems", list prem @: prems]
  ) b c

let prod (b : out) (p : prod) =
  phrase (fun b (ProdD (qs, g, e, prems)) ->
    con b "ProdD" ["qs", list quant @: qs; "g", sym @: g; "e", exp @: e; "prems", list prem @: prems]
  ) b p

let hintdef (b : out) (hd : hintdef) =
  phrase (fun b hd' ->
    match hd' with
    | TypH (x, hints) -> con b "TypH" ["id", id @: x; "hints", list hint @: hints]
    | RelH (x, hints) -> con b "RelH" ["id", id @: x; "hints", list hint @: hints]
    | DecH (x, hints) -> con b "DecH" ["id", id @: x; "hints", list hint @: hints]
    | GramH (x, hints) -> con b "GramH" ["id", id @: x; "hints", list hint @: hints]
    | RuleH (x1, x2, hints) -> con b "RuleH" ["id1", id @: x1; "id2", id @: x2; "hints", list hint @: hints]
  ) b hd

let rec def (b : out) (d : def) = mk b (def' @: d.it) d.at

and def' (b : out) (d : def') =
  match d with
  | TypD (x, ps, insts) -> con b "TypD" ["id", id @: x; "ps", list param @: ps; "insts", list inst @: insts]
  | RelD (x, ps, op, t, rules) ->
    con b "RelD" ["id", id @: x; "ps", list param @: ps; "op", mixop @: op; "t", typ @: t; "rules", list rule @: rules]
  | DecD (x, ps, t, clauses) ->
    con b "DecD" ["id", id @: x; "ps", list param @: ps; "t", typ @: t; "clauses", list clause @: clauses]
  | GramD (x, ps, t, prods) ->
    con b "GramD" ["id", id @: x; "ps", list param @: ps; "t", typ @: t; "prods", list prod @: prods]
  | RecD ds -> con b "RecD" ["ds", list def @: ds]
  | HintD hd -> con b "HintD" ["hd", hintdef @: hd]


(* Scripts *)

(* The hint ids the Lean backend tests for (see the Lean namespace SpecTec.Middlend.Hintids, in
   SpecTec/Backend/Lean/Util.lean). *)
let hint_ids = [
  "wf_rel_id", Middlend.Undep.wf_rel_id;
  "wf_func_id", Middlend.Undep.wf_func_id;
  "type_family_hint_id", Middlend.Typefamilyremoval.type_family_hint_id;
  "projection_hint_id", Middlend.Typefamilyremoval.projection_hint_id;
  "axiom_hint_id", Middlend.Deftorel.axiom_hint_id;
  "builtin_hint_id", Backend_interpreter.Interpreter.builtin_hint_id;
]

let script (b : out) (s : script) =
  obj b [
    "format", str @: format_version;
    "print_il_notes", bool @: !Il.Print.print_notes;
    "hint_ids", (fun b -> obj b (List.map (fun (k, v) -> k, str @: v) hint_ids));
    "script", (fun b ->
      Buffer.add_char b '[';
      List.iteri (fun i d -> if i > 0 then Buffer.add_string b ",\n"; def b d) s;
      Buffer.add_char b ']');
  ]

let string_of_script (s : script) : string =
  let b = Buffer.create (1 lsl 20) in
  script b s;
  Buffer.add_char b '\n';
  Buffer.contents b
