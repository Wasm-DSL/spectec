/-
TEST ONLY (library `SpecTecTest`, not part of the library `SpecTec` or of the executable `spectec-lean`).

`ToJson` instances that MIRROR the `FromJson` instances of `SpecTec/Il/Json.lean`: they write the format that
`../../il_json.ml` writes, so that the test executable `json-roundtrip` (`Test/JsonRoundtrip.lean`) can decode an IL
JSON file with `SpecTec.Il.Json.input_of_string` and re-encode the decoded value. Comparing the original and the
re-encoded file as JSON values shows every field the reader ignores or misreads.

As in `Il/Json.lean`, the AST instances are DERIVED (`deriving instance ToJson`, same type list), so their format is
fixed by the declarations in `Il/Ast.lean`. Hand-written instances, one per hand-written `FromJson` instance:
* `Unit`: `null`, what `il_json.ml` writes for the `()` of `Mixop.Arg ()` (the reader's `FromJson Unit` accepts any
  value; core's `ToJson Unit` would write `{}`);
* `Region`: `[file, line, column, line, column]` when both ends are in the same file (as `il_json.ml` writes it),
  `[file, line, column, file, line, column]` otherwise;
* `Phrase α`: `[it, region]`; `NotePhrase α β`: `[it, region, note]`; `Atom.Info`: `[def, case]`;
* `Num.Num`: `{"Nat": n}`, `{"Int": i}`, `{"Rat": [num, den]}`, `{"Real": "<16 lowercase hex digits of the bits>"}`.
-/
import Lean.Data.Json
import SpecTec.Il.Json

namespace SpecTec.Test.IlToJson
open Lean (Json ToJson toJson)
open SpecTec.Util.Source
open SpecTec.Xl
open SpecTec.Il.Ast

/-! ## Leaf types (hand-written) -/

instance (priority := high) : ToJson Unit := ⟨fun _ => Json.null⟩

instance : ToJson Region where
  toJson r :=
    if r.right.file == r.left.file then
      Json.arr #[toJson r.left.file, toJson r.left.line, toJson r.left.column,
                 toJson r.right.line, toJson r.right.column]
    else
      Json.arr #[toJson r.left.file, toJson r.left.line, toJson r.left.column,
                 toJson r.right.file, toJson r.right.line, toJson r.right.column]

instance [ToJson α] : ToJson (Phrase α) where
  toJson p := Json.arr #[toJson p.it, toJson p.at_]

instance [ToJson α] [ToJson β] : ToJson (NotePhrase α β) where
  toJson p := Json.arr #[toJson p.it, toJson p.at_, toJson p.note]

instance : ToJson Atom.Info where
  toJson i := Json.arr #[toJson i.def_, toJson i.case_]

/-- The IEEE-754 bits of a `Float` as 16 lowercase hexadecimal digits (OCaml: `Printf.sprintf "%016Lx"
(Int64.bits_of_float r)`); the inverse of `SpecTec.Il.Json.float_of_hex_bits`. -/
def hex_bits_of_float (r : Float) : String :=
  let bits := r.toBits
  String.ofList ((List.range 16).reverse.map fun i => Nat.digitChar ((bits >>> (4 * i).toUInt64) &&& 15).toNat)

#guard hex_bits_of_float 1.0 == "3ff0000000000000"
#guard hex_bits_of_float (-0.0) == "8000000000000000"
#guard hex_bits_of_float 0.1 == "3fb999999999999a"
#guard (SpecTec.Il.Json.float_of_hex_bits (hex_bits_of_float 2.5)).toOption.map Float.toBits == some (2.5 : Float).toBits
/- Lean's `Float.ofBits` canonicalizes EVERY NaN (any payload, either sign) to `7ff8000000000000`
(`Float.Model.ofBits`), so `float_of_hex_bits` refuses every other NaN pattern (OCaml's `nan` is `7ff8000000000001`,
x86's `0.0 /. 0.0` is `fff8000000000000`), as `il_json.ml` refuses to write one. Infinities and signed zeros keep
their bits. -/
#guard (Float.ofBits 0xfff8000000000000).toBits == 0x7ff8000000000000
#guard (SpecTec.Il.Json.float_of_hex_bits "7ff8000000000001").toOption.isNone
#guard (SpecTec.Il.Json.float_of_hex_bits "fff8000000000000").toOption.isNone
#guard (SpecTec.Il.Json.float_of_hex_bits "7ff8000000000000").toOption.map hex_bits_of_float == some "7ff8000000000000"
#guard (SpecTec.Il.Json.float_of_hex_bits "fff0000000000000").toOption.map hex_bits_of_float == some "fff0000000000000"

instance : ToJson Num.Num where
  toJson
    | .Nat n => Json.mkObj [("Nat", toJson n)]
    | .Int i => Json.mkObj [("Int", toJson i)]
    | .Rat q => Json.mkObj [("Rat", Json.arr #[toJson q.num, toJson q.den])]
    | .Real r => Json.mkObj [("Real", toJson (hex_bits_of_float r))]

/-! ## Derived instances (the type list of `Il/Json.lean`) -/

deriving instance ToJson for Atom.Atom'
deriving instance ToJson for Bool.Typ, Bool.Unop, Bool.Binop, Bool.Cmpop
deriving instance ToJson for Num.Typ, Num.Unop, Num.Binop, Num.Cmpop
deriving instance ToJson for Mixop.Mixop
deriving instance ToJson for Optyp, Unop, Binop, Cmpop, Check, HintExp, Hint
deriving instance ToJson for Iter, Typ, Typ', Exp, Exp', Path, Path', Sym, Sym', Arg, Arg'
deriving instance ToJson for Param, Param'
deriving instance ToJson for Prem, Prem'
deriving instance ToJson for Deftyp', Inst', Rule', Clause', Prod', Hintdef'
deriving instance ToJson for Def, Def'

/-! ## Top level -/

/-- `{"format": .., "print_il_notes": bool, "hint_ids": {name: string, ...}, "script": [def, ...]}`, the top level
`il_json.ml` writes. The format string is the one `input_of_string` checked (it is not stored in `Input`). -/
def json_of_input (i : SpecTec.Il.Json.Input) : Json :=
  Json.mkObj [
    ("format", toJson SpecTec.Il.Json.format_version),
    ("print_il_notes", toJson i.print_il_notes),
    ("hint_ids", Json.mkObj (i.hint_ids.map fun (k, v) => (k, toJson v))),
    ("script", toJson i.script)]

end SpecTec.Test.IlToJson
