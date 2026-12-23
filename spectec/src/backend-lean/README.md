# spectec-lean: the Lean backend of SpecTec, written in Lean

Stage 1 of a Lean-in-Lean backend: a faithful port of the OCaml backend (the `*.ml` files of this directory, `spectec --lean`). Given the IL after the same
middle-end passes, it writes byte for byte the Lean file `spectec --lean` writes (same warnings on stderr, same exit
codes for translation errors). It is the starting point for a backend that is easier to reason about and to prove
things about; it does NOT replace the OCaml backend yet.

## Layout

- `Main.lean`: the executable `spectec-lean`.
- `SpecTec/Backend/Lean/*`: the port of `backend.ml` (split into `Backend/{Exp,Prem,Types}.lean` and
  `Backend.lean`), `render.ml` (`Render`, with a small `Doc` in place of the part of PPrint it uses), `lean_ast.ml`,
  `lean_builder.ml`, `lean_utils.ml` and `whole_file_analyses.ml`.
- `SpecTec/Il/*`, `SpecTec/Xl/*`, `SpecTec/Util/*`: the IL and what it depends on, taken from an earlier full port of
  SpecTec to Lean (`Ast`, `Eq`, `Walk`, `Iter`, `Print`, ...). `SpecTec/Il/Json.lean` is the JSON reader.
  `SpecTec/Middlend/Hintids.lean` holds copies of the hint-id strings of the OCaml passes that the backend tests for.
- `Test/`: the test executable `json-roundtrip` (below).

Conventions of the port: the Lean code keeps the OCaml function names, structure and case order; an OCaml type `foo`
is `Foo` (a constructor's argument names are part of the JSON format, see below), the OCaml field `at` is `at_`, and
an OCaml exception is a `Util.Error.Exn` thrown in the `Result` (`Except`) monad, or in `PartialM` for code that
may not terminate (see `SpecTec/Util/Error.lean`); there is no `partial def`.

## Build

```
cd spectec/src/backend-lean
lake build                    # .lake/build/bin/spectec-lean
lake build json-roundtrip     # optional: .lake/build/bin/json-roundtrip (test only)
```

The project is built with the Lean version in `lean-toolchain` (v4.36.0; `elan` installs it), the version the port
was developed and tested with. The Lean files it GENERATES target another toolchain, the one of the separate project
`spectec/test-lean/test-environment` (v4.32.0), as those of `spectec --lean` do.

## Run

```
spectec <spec files> --lean-il-json -o il.json      # OCaml side: the IL after the --lean passes, as JSON
spectec-lean il.json -o out.lean                    # Lean side; without -o the result goes to stdout
```

`--lean-il-json` selects the Lean target (so `--lean` may be given too or left out) and writes the IL instead of the
Lean file. `spectec <spec files> --lean -o ref.lean && diff ref.lean out.lean` must print nothing.
`--print-il-notes` is carried in the JSON. Warnings go to stderr in the order the OCaml prints them.
Exit codes: 0 ok; 1 a translation error, or a JSON file that cannot be decoded; 2 a usage error, an uncaught
exception, too many `-o` files, or an I/O error. Environment: `SPECTEC_ARGV0` (the program name printed in
"uncaught exception" lines; default `spectec-lean`), `SPECTEC_LEAN_TIMING=1` (phase timings on stderr).
`spectec-lean --help` prints the same summary.

## Test

`./test.sh` runs wasm-1.0, wasm-2.0, wasm-3.0 and `doc/example/NanoWasm.spectec` through both paths and compares
the Lean files and the stderr (it prints SKIP when neither `spectec-lean` nor `lake` is available; it is not part of
`dune runtest`). `ROUNDTRIP=1 ./test.sh` also checks the JSON reader with `json-roundtrip`: it decodes a file with the
reader of `spectec-lean`, re-encodes the decoded value (`Test/IlToJson.lean`) and the result must equal the input as
a JSON value, so a field that the reader ignores or misreads shows up. `Test/IlToJson.lean` also holds `#guard`
tests that run when it is built.

The scratch harness used during development ran 262 specs that produce JSON: 250 identical outputs and 12
identical failures.

## The JSON format (`il_json.ml` writes, `SpecTec/Il/Json.lean` reads)

The module doc of `SpecTec/Il/Json.lean` is the normative description. In short:

- Top level: `{"format": "spectec-il-json-2", "print_il_notes": bool, "hint_ids": {...}, "script": [def, ...]}`.
  `spectec-lean` refuses another `format`, and a file whose `hint_ids` differ from `SpecTec.Middlend.Hintids` (the
  OCaml constants are copied, not shared).
- Most of the format is derived (`deriving instance FromJson`) from the Lean declarations in `SpecTec/Il/Ast.lean`:
  a constructor without arguments is `"C"`, one with arguments is `{"C": {"<argument name>": ...}}`; pairs and
  OCaml tuples are arrays (a triple `(a, b, c)` is `[a, [b, c]]`); an option is `null` or the value. The recursive
  phrase types are `{"mk": {"it": ..., "at_": ..., ["note": ...]}}`. A hint expression is the derived `HintExp`:
  `{"BoolE": {"b": ...}}` or `{"Other": {"s": ...}}` (the backend only asks whether it is `BoolE true`).
  So RENAMING a constructor or an argument in `Il/Ast.lean` changes the format: change `il_json.ml` too, and bump
  `format_version` in both files.
- Hand-written: region `[file, l, c, l, c]` (or `[file, l, c, file, l, c]` when the ends are in different files),
  phrase `[it, region]`, atom `[atom', region, [def, case]]`, numbers `{"Nat": n}`, `{"Int": i}`,
  `{"Rat": [n, d]}`, `{"Real": "<16 hex digits of the IEEE bits>"}`.
- Limits: every string must be valid UTF-8, and a real that is a NaN must be the canonical NaN 7ff8000000000000
  (Lean's `Float.ofBits` turns every NaN into that one). `spectec --lean-il-json` reports a violation as
  `<region>: IL JSON error: ...` (exit 1; the region of the text literal, grammar text symbol or real literal, empty
  for any other string); `--lean` itself is not affected.

## Differences from the OCaml backend (on purpose)

`remove_overlapping_clauses` in `backend.ml` no longer evaluates IL expressions (no `Il.Eval`), in both
backends: a clause is dropped when an earlier kept clause has the same arguments and either no premises or the same
premises (so a premise-free earlier clause shadows any later clause with equal arguments), with a warning when the
dropped clause has a syntactically different right-hand side. This changes the OCaml backend too (it is part of this
work), and the Lean port follows it. Everything else is bug-for-bug the same as the OCaml.
