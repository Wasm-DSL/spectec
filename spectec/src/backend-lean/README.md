# backend-lean: the Lean backend of SpecTec

The Lean backend of SpecTec is a Lean program, `spectec-lean` (the Lake project in this directory). It reads the IL
that the OCaml `spectec` produced and writes the Lean file of `spectec --lean`. The one OCaml file here is
`il_json.ml` (dune library `backend_lean`), the JSON writer that hands the IL over.

## Layout

- `Main.lean`: the executable `spectec-lean` (command line, error reporting, exit codes).
- `SpecTec/Il/Ast.lean`: the IL embedded in Lean, with what it is built from (regions and phrases, atoms, mixops,
  operators, numbers), its instances and the small functions on it that the backend uses.
- `SpecTec/Il/Json.lean`: the JSON reader (`input_of_string`, `Input`).
- `SpecTec/Backend/Lean/`: the backend. `Backend.lean` (entry point `create_script`) and `Exp.lean`, `Prem.lean` and
  `Types.lean` translate the IL into a Lean syntax tree (`Lean_ast.lean`, `Lean_builder.lean`, `Lean_utils.lean`),
  after a whole-script analysis (`Whole_file_analyses.lean`). `Render.lean` and `Doc.lean` print that tree.
  `Il_print.lean`, `Il_eq.lean` and `Il_walk.lean` are the IL algorithms the backend uses: printing for error messages,
  equality modulo regions, and traversals. `Util.lean` holds the rest: OCaml exceptions as `Except`, OCaml library
  emulation, termination helpers and the hint ids.
- `Test/`: the test executable `json-roundtrip`. `test.sh`: the end-to-end test (see Tests).
- `il_json.ml`, `dune`: the OCaml JSON writer.

The namespaces keep the names of the OCaml modules that the code ports (`SpecTec.Util.Source`, `SpecTec.Xl.Atom`,
`SpecTec.Il.Print`, ...). They do not follow the file layout.

## Build

```
cd spectec/src/backend-lean
lake build                    # .lake/build/bin/spectec-lean
lake build json-roundtrip     # test only: .lake/build/bin/json-roundtrip
```

The project uses the Lean version in `lean-toolchain` (v4.36.0; `elan` installs it). The generated Lean files target
the toolchain of `spectec/test-lean/test-environment` (v4.32.0), a separate project. `make exe` and `dune build` do not
build `spectec-lean`.

## How `spectec --lean` runs it

After the middle-end passes, `spectec --lean` (in `exe-spectec/main.ml`) writes the IL as JSON to a temporary file
`$TMPDIR/spectec-il-XXXXXX.json`. It then runs `SPECTEC_ARGV0=<its argv0> spectec-lean TMP.json [-o OUT]` and deletes
the file afterwards, also after an error. Without `-o` the Lean file goes to stdout. Two or more `-o` give "too many
output file names" (exit 2). `-l` also logs the command. The first of these executables is used:

1. `$SPECTEC_LEAN`, if it is set and not empty. If it is not a file, spectec stops with an error, exit 2.
2. `A/src/backend-lean/.lake/build/bin/spectec-lean`, for the first ancestor `A` of the directory of the spectec
   executable that has it. This is the in-tree build, for `spectec/spectec` and `_build/.../main.exe`.
3. `spectec-lean` on `$PATH`. If there is none, spectec says so and exits with 2.

`spectec --lean-il-json [-o OUT.json]` runs the same passes and writes the same JSON instead. With it, the two halves
can be run separately: `spectec-lean OUT.json [-o OUT.lean]`. `--print-il-notes` is carried in the JSON.

Exit codes (`spectec-lean --help` prints them):
- 0: ok.
- 1: a translation error (`<region>: <message>`), or a JSON file that cannot be decoded.
- 2: a usage error, an uncaught exception (`<argv0>: uncaught exception ...`), too many `-o`, or an I/O error.

`spectec --lean` passes on 0, 1 and 2. For any other status it prints a message and exits with 2. Warnings go to
stderr, in the order the OCaml backend printed them. `SPECTEC_LEAN_TIMING=1` prints the time of each phase.

## Tests

- `spectec/test-lean` (`dune runtest` there) is the regression test of the generated Lean: it compares with the goldens
  in `test-environment/`. Its rules need a built `spectec-lean`. Dune does not track it, so after rebuilding it run
  `dune clean`.
- `./test.sh` runs wasm-1.0, wasm-2.0, wasm-3.0 and NanoWasm both through `spectec --lean` and through
  `--lean-il-json` plus `spectec-lean`. It compares the Lean files, stdout, stderr and exit codes. It is not part of
  `dune runtest`.
- `ROUNDTRIP=1 ./test.sh` also runs `json-roundtrip` on each JSON file. That tool decodes the file with the reader of
  `spectec-lean` and re-encodes it (`Test/IlToJson.lean`); the result must equal the input as a JSON value. So a field
  that the reader ignores or misreads shows up.

## The JSON format (`il_json.ml` writes, `SpecTec/Il/Json.lean` reads)

The module doc of `SpecTec/Il/Json.lean` is the normative description. In short:

- The top level is `{"format": "spectec-il-json-2", "print_il_notes": bool, "hint_ids": {...}, "script": [def, ...]}`.
  `spectec-lean` refuses another format. It also refuses `hint_ids` that differ from its own copies
  (`SpecTec.Middlend.Hintids`).
- Most of the format is derived from the declarations in `SpecTec/Il/Ast.lean`. A constructor is `"C"` or
  `{"C": {"<argument name>": ...}}`, a pair is `[a, b]` (an OCaml triple is `[a, [b, c]]`), and an option is `null` or
  the value. Renaming a constructor or an argument therefore changes the format. When you do that, change
  `il_json.ml` too and bump `format_version` in both files.
- Leaf types are hand-written: a region is `[file, l, c, l, c]`, a phrase `[it, region]`, an atom
  `[atom', region, [def, case]]`, and a number `{"Nat": n}`, `{"Int": i}`, `{"Rat": [n, d]}` or `{"Real": "<IEEE bits
  in hex>"}`.
- Limits: every string must be valid UTF-8, and a NaN must be the canonical one. Otherwise `--lean` and
  `--lean-il-json` stop with `<region>: IL JSON error: ...` (exit 1).

## Overlapping function clauses

`remove_overlapping_clauses` (`Types.lean`) drops a function clause when an earlier kept clause has the same arguments
and either no premises or the same premises. The test is syntactic: it uses `Il_eq.lean`, ignores regions and does
not evaluate. If the dropped clause has a different right-hand side, the backend warns. Lemmas in `Types.lean` state
what the rule keeps and drops.

## History

- Stage 1 (done): a byte-identical port of the OCaml backend. The OCaml original is the backend at commit 2de84414c
  (`git show 2de84414c:spectec/src/backend-lean/backend.ml`; `lean_ast.ml`, `render.ml`, `lean_builder.ml`,
  `lean_utils.ml` and `whole_file_analyses.ml` are next to it). That commit also introduced the overlap rule above, in
  place of the OCaml backend's earlier evaluation with `Il.Eval`. The port then replaced the OCaml backend. It has the
  same output, warnings, error messages and exit codes. The differences: an uncaught exception prints no OCaml
  backtrace, the JSON limits above apply to `--lean` as well, and "too many output file names" comes before the backend
  runs.
- Stage 2 (planned): a redesign of the backend for proofs about it.
