/-
The JSON reader of `spectec-lean`: `input_of_string` decodes the IL (the types of `Il/Ast.lean`) and the settings
around it (`Input`) from the JSON that `il_json.ml` (next to this Lake project; `spectec --lean`, `spectec
--lean-il-json`) writes. No OCaml counterpart. This module doc is the normative description of the format: `il_json.ml`
must write exactly this.

Most instances are DERIVED (`deriving instance FromJson`), so the format of an AST node is fixed by its Lean
declaration in `Il/Ast.lean`:
* a constructor without arguments is the string `"C"`; a constructor with arguments is
  `{"C": {"<argument name>": value, ...}}`; a structure is an object with one key per field; a pair is `[a, b]` (so an
  OCaml triple `(a, b, c)` is `[a, [b, c]]`); an option is `null` or the value; a list is an array;
* the recursive phrase types (`Typ`, `Exp`, `Path`, `Sym`, `Arg`, `Param`, `Prem`, `Def`) are single-constructor
  inductives: `{"mk": {"it": .., "at_": region}}`, with a third key `"note"` (the type of the node) for `Exp` and
  `Path`;
* a hint expression (`HintExp`; an EL expression in the OCaml) is `{"BoolE": {"b": bool}}` or
  `{"Other": {"s": "<El.Print text>"}}` (the backend only asks whether it is `BoolE true`);
* `Mixop.Arg ()` is `{"Arg": {"x": null}}`: its argument has type `Unit`, whose instance below accepts any value.
Renaming a constructor or an argument in `Il/Ast.lean` therefore changes the format: `il_json.ml` must be changed
with it, and `format_version` bumped in both files (as for any other change of the output for an unchanged IL).

Hand-written instances (compact formats for the leaf types that occur at every node):
* `Region`: `[file, line, column, line, column]` (both ends in the same file) or `[file, line, column, file, line, column]`;
* `Phrase α` (ids, deftyp, inst, rule, clause, prod, hintdef): `[it, region]`; `NotePhrase α β` (atoms, the note is
  the `Atom.Info`): `[it, region, note]`; `Atom.Info`: `[def, case]`;
* `Num.Num`: `{"Nat": n}`, `{"Int": i}`, `{"Rat": [num, den]}`, `{"Real": "<16 hex digits: the IEEE-754 bits>"}`.

The top level is `{"format": "spectec-il-json-2", "print_il_notes": bool, "hint_ids": {name: string, ...},
"script": [def, ...]}`. `print_il_notes` is the `--print-il-notes` setting of the OCaml run (it changes the text of
some failure messages, through `Il.Print.Config`); `hint_ids` are the hint-id strings of the OCaml that the backend
tests for (`Main.lean` checks them against `SpecTec.Middlend.Hintids`, in `Backend/Lean/Util.lean`).

Limits of the JSON route (`il_json.ml` reports both as `<region>: IL JSON error: ...`, exit code 1; the region is that
of the text literal, grammar text symbol or real literal, and empty for any other string):
* every string of the IL must be valid UTF-8 (JSON and a Lean `String` cannot carry other bytes);
* a `Real` NaN must have the canonical bits `7ff8000000000000`: `Float.ofBits` canonicalizes every NaN to them, so the
  sign of OCaml's `-nan` (and any payload) could not be kept. `float_of_hex_bits` refuses the other NaN patterns too.
-/
import Lean.Data.Json
import SpecTec.Il.Ast

namespace SpecTec.Il.Json
open Lean (Json FromJson fromJson?)
open SpecTec.Util.Source
open SpecTec.Xl
open SpecTec.Il.Ast

/-- The format version written by `il_json.ml` (`format_version`). -/
def format_version : String := "spectec-il-json-2"

/-! ## Leaf types (hand-written) -/

instance : FromJson Unit := ⟨fun _ => pure ()⟩

instance : FromJson Region where
  fromJson? j := do
    let a ← j.getArr?
    match a.toList with
    | [f, l1, c1, l2, c2] =>
      let f ← f.getStr?
      pure { left := { file := f, line := ← fromJson? l1, column := ← fromJson? c1 },
             right := { file := f, line := ← fromJson? l2, column := ← fromJson? c2 } }
    | [f1, l1, c1, f2, l2, c2] =>
      pure { left := { file := ← f1.getStr?, line := ← fromJson? l1, column := ← fromJson? c1 },
             right := { file := ← f2.getStr?, line := ← fromJson? l2, column := ← fromJson? c2 } }
    | _ => throw s!"region: expected [file, line, column, (file,) line, column], got {j.compress}"

instance [FromJson α] : FromJson (Phrase α) where
  fromJson? j := do
    match (← j.getArr?).toList with
    | [it, at_] => pure { it := ← fromJson? it, at_ := ← fromJson? at_ }
    | _ => throw s!"phrase: expected [it, region], got {j.compress}"

instance [FromJson α] [FromJson β] : FromJson (NotePhrase α β) where
  fromJson? j := do
    match (← j.getArr?).toList with
    | [it, at_, note] => pure { it := ← fromJson? it, at_ := ← fromJson? at_, note := ← fromJson? note }
    | _ => throw s!"note phrase: expected [it, region, note], got {j.compress}"

instance : FromJson Atom.Info where
  fromJson? j := do
    match (← j.getArr?).toList with
    | [d, c] => pure { def_ := ← d.getStr?, case_ := ← c.getStr? }
    | _ => throw s!"atom info: expected [def, case], got {j.compress}"

/-- 16 hexadecimal digits → the `Float` with these IEEE-754 bits. `Float.ofBits` would turn every NaN into the
canonical `7ff8000000000000` (sign and payload lost), so any other NaN pattern is refused, as `il_json.ml` refuses to
write it; infinities, signed zeros and subnormals keep their bits. -/
def float_of_hex_bits (s : String) : Except String Float := do
  if s.length != 16 then throw s!"real: expected 16 hex digits, got {s}"
  let digit (c : Char) : Except String UInt64 :=
    if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat).toUInt64
    else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10).toUInt64
    else throw s!"real: bad hex digit in {s}"
  let bits ← s.toList.foldlM (fun acc c => do pure (acc * 16 + (← digit c))) (0 : UInt64)
  -- a NaN: all exponent bits set and a nonzero fraction
  if bits &&& 0x7ff0000000000000 == 0x7ff0000000000000 && bits &&& 0x000fffffffffffff != 0
      && bits != 0x7ff8000000000000 then
    throw s!"real: the NaN {s} is not the canonical 7ff8000000000000, which is the only NaN a Lean Float keeps"
  pure (Float.ofBits bits)

instance : FromJson Num.Num where
  fromJson? j := do
    if let .ok n := j.getObjVal? "Nat" then return .Nat (← fromJson? n)
    if let .ok i := j.getObjVal? "Int" then return .Int (← fromJson? i)
    if let .ok q := j.getObjVal? "Rat" then
      match (← q.getArr?).toList with
      | [n, d] => return .Rat { num := ← fromJson? n, den := ← fromJson? d }
      | _ => throw s!"rat: expected [num, den], got {q.compress}"
    if let .ok r := j.getObjVal? "Real" then return .Real (← float_of_hex_bits (← r.getStr?))
    throw ("num: expected an object with key Nat, Int, Rat or Real, got " ++ j.compress)

/-! ## Derived instances -/

deriving instance FromJson for Atom.Atom'
deriving instance FromJson for Bool.Typ, Bool.Unop, Bool.Binop, Bool.Cmpop
deriving instance FromJson for Num.Typ, Num.Unop, Num.Binop, Num.Cmpop
deriving instance FromJson for Mixop.Mixop
deriving instance FromJson for Optyp, Unop, Binop, Cmpop, Check, HintExp, Hint
deriving instance FromJson for Iter, Typ, Exp, Sym, Arg
deriving instance FromJson for Param
deriving instance FromJson for Prem
deriving instance FromJson for Deftyp', Inst', Rule', Clause', Prod', Hintdef'
deriving instance FromJson for Def

/-! ## Top level -/

/-- The contents of an IL JSON file. -/
structure Input where
  /-- The `--print-il-notes` setting of the OCaml run that wrote the JSON (for `Il.Print.Config.print_notes`). -/
  print_il_notes : Bool
  /-- The hint-id strings of the OCaml middle-end/backends that the Lean backend tests for (name ↦ string). -/
  hint_ids : List (String × String)
  script : Script

/-- Parse and decode an IL JSON file (see the module doc for the format). -/
def input_of_string (s : String) : Except String Input := do
  let j ← Json.parse s
  let fmt ← (← j.getObjVal? "format").getStr?
  if fmt != format_version then
    throw s!"IL JSON: format {fmt}, expected {format_version}"
  let print_il_notes ← (← j.getObjVal? "print_il_notes").getBool?
  let ids ← (← j.getObjVal? "hint_ids").getObj?
  let hint_ids ← ids.toList.mapM (fun ⟨k, v⟩ => do pure (k, ← v.getStr?))
  let script ← fromJson? (α := Script) (← j.getObjVal? "script")
  pure { print_il_notes, hint_ids, script }

end SpecTec.Il.Json
