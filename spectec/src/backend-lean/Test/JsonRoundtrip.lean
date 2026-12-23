/-
TEST ONLY: the executable `json-roundtrip` (lakefile target, not built by default: `lake build json-roundtrip`).

  json-roundtrip IN.json [-o] OUT.json

reads an IL JSON file (written by `spectec --lean-il-json`), decodes it with `SpecTec.Il.Json.input_of_string` (the
reader of `spectec-lean`), re-encodes the decoded value with the `ToJson` instances of `Test.IlToJson` (top level:
format, print_il_notes, hint_ids, script) and writes it to OUT.json (compact, object keys sorted, newline-terminated).
Comparing IN and OUT as JSON values then shows every field the reader ignores or misreads.
Exit code: 0 on success, 1 when IN cannot be decoded (message on stderr), 2 on a usage error.
-/
import SpecTec.Il.Json
import Test.IlToJson

open SpecTec.Test.IlToJson

def usage : IO UInt32 := do
  IO.eprintln "usage: json-roundtrip IN.json [-o] OUT.json"
  pure 2

def roundtrip (inp out : String) : IO UInt32 := do
  let s ← IO.FS.readFile inp
  match SpecTec.Il.Json.input_of_string s with
  | .error e =>
    IO.eprintln s!"{inp}: {e}"
    pure 1
  | .ok i =>
    IO.FS.writeFile out ((json_of_input i).compress ++ "\n")
    pure 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [inp, "-o", out] => roundtrip inp out
  | [inp, out] => if out.startsWith "-" || inp.startsWith "-" then usage else roundtrip inp out
  | _ => usage
