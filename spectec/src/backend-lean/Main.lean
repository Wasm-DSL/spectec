/-
The executable `spectec-lean`, the Lean backend as a program: it reads an IL that `spectec --lean-il-json` wrote
(`spectec --lean` writes it to a temporary file and runs `spectec-lean` on it, see README.md) and does what the `Lean`
arm of the OCaml driver `exe-spectec/main.ml` and the exception handlers of its main function did with the OCaml
backend (at commit 2de84414c, see `SpecTec/Backend/Lean/Backend.lean`).

Usage: `spectec-lean IN.json [-o OUT.lean]`; `-h`/`-help`/`--help` prints the usage and the exit codes (exit 0).

* The command line is read as OCaml's `Arg` reads the driver's: an argument that starts with `-` must be a known
  option (otherwise "unknown option", exit 2); the other arguments are input files until `-o`, and output files after
  it. Exactly one input file is accepted (otherwise the usage line, exit 2).
* `IN.json` is decoded (`Il.Json.input_of_string`); its `hint_ids` must be exactly the hint-id constants of this
  program (`SpecTec.Middlend.Hintids` in `SpecTec/Backend/Lean/Util.lean`), otherwise it stops with a message (exit 1): the JSON was written by a SpecTec
  whose hint ids differ from the ones this port was made for.
* The backend (`Backend.create_script`, with the `--print-il-notes` setting that the JSON carries) and the renderer
  (`Render.render_script_to_string`) run; the warnings of the backend go to stderr, in order (OCaml prints them while
  the backend runs, so before any error message).
* With `-o OUT.lean` the rendered text is written to that file exactly; without, it is printed followed by a newline
  (OCaml `print_endline`); two or more output files give "too many output file names" (exit 2), after the backend has
  run (when spectec-lean is run by hand; `spectec --lean` checks this itself before running it). The order is that of
  the OCaml driver at commit 2de84414c.
* An exception of the backend or the renderer is reported as the OCaml driver does: `Util.Error.Error (at, msg)` as
  `<region>: <msg>` (exit 1); any other exception as `<argv0>: uncaught exception <Printexc.to_string exn>` (exit 2;
  the OCaml then prints a backtrace, which is not reproduced). `argv0` is `$SPECTEC_ARGV0` if set, else
  `spectec-lean` (Lean's `main` does not receive `Sys.argv.(0)`).
* An I/O error (input not readable, output not writable) is reported as the OCaml driver reports a `Sys_error`:
  `<file>: <system message>` (exit 2).
* `$SPECTEC_LEAN_TIMING` set: the time of each phase goes to stderr (no OCaml counterpart).
-/
import SpecTec.Il.Json
import SpecTec.Backend.Lean.Util
import SpecTec.Backend.Lean.Backend
import SpecTec.Backend.Lean.Render

namespace SpecTec.LeanMain
open SpecTec.Util.Error (Exn)
open SpecTec.Util.OCaml

/-- The hint ids the Lean backend tests for, as (key in the JSON's `hint_ids`, see `il_json.ml`; the constant of this
program). -/
def lean_hint_ids : List (String × String) := [
  ("wf_rel_id", SpecTec.Middlend.Hintids.wf_rel_id),
  ("wf_func_id", SpecTec.Middlend.Hintids.wf_func_id),
  ("type_family_hint_id", SpecTec.Middlend.Hintids.type_family_hint_id),
  ("projection_hint_id", SpecTec.Middlend.Hintids.projection_hint_id),
  ("axiom_hint_id", SpecTec.Middlend.Hintids.axiom_hint_id),
  ("builtin_hint_id", SpecTec.Middlend.Hintids.builtin_hint_id)]

/-- `none` if the JSON's hint ids are exactly `lean_hint_ids` (as a map), else what is wrong. -/
def check_hint_ids (json_ids : List (String × String)) : Option String :=
  match lean_hint_ids.find? (fun kv => json_ids.lookup kv.1 != some kv.2) with
  | some (k, v) =>
    match json_ids.lookup k with
    | none => some ("the IL JSON does not give the hint id " ++ k ++ " (spectec-lean has \"" ++ v ++ "\")")
    | some v' => some ("the hint id " ++ k ++ " is \"" ++ v' ++ "\" in the IL JSON but \"" ++ v ++
        "\" in spectec-lean (SpecTec.Middlend.Hintids)")
  | none =>
    match json_ids.find? (fun kv => (lean_hint_ids.lookup kv.1).isNone) with
    | some (k, v') => some ("the IL JSON gives the hint id " ++ k ++ " = \"" ++ v' ++ "\", unknown to spectec-lean")
    | none => none

/-- `Printexc.to_string exn` for the exceptions that can escape the backend and the renderer. An `assert` site is
given as `"file:line:column"` (`Util.Error.assert_` in `SpecTec/Backend/Lean/Prem.lean`); OCaml prints
`File "file", line L, characters C-(C+6): Assertion failed`. -/
def uncaught_exception_string : Exn → String
  | .assert_failure loc =>
    match Str.split_on_char ':' loc with
    | [file, line, col] =>
      match line.toNat?, col.toNat? with
      | some l, some c =>
        "File \"" ++ file ++ "\", line " ++ toString l ++ ", characters " ++ toString c ++ "-" ++ toString (c + 6) ++
          ": Assertion failed"
      | _, _ => Exn.to_string (.assert_failure loc)
    | _ => Exn.to_string (.assert_failure loc)
  | e => Exn.to_string e

/-- `prerr_endline s`, after flushing stdout (`flush_all ()` of the OCaml handlers). -/
def eprintln_flush (s : String) : IO Unit := do
  (← IO.getStdout).flush
  let e ← IO.getStderr
  e.putStr (s ++ "\n")
  e.flush

/-- The `with` arms of the OCaml driver (`exe-spectec/main.ml`) for an exception of the backend or the renderer;
returns the exit code.
(`Error`: the "(after pass …)" prefix of the OCaml is only added to messages that start with "validation", which the
backend's never do: they all start with "Lean4 translation error: ".) -/
def handle (argv0 : String) : Exn → IO UInt32
  | .error at_ msg => do
    (← IO.getStdout).flush
    SpecTec.Util.Error.print_error at_ msg
    pure 1
  | e => do
    eprintln_flush (argv0 ++ ": uncaught exception " ++ uncaught_exception_string e)
    pure 2

/-- What the command line asks for. -/
inductive Request where
  /-- Translate: the input files and the output files, in order. -/
  | run (inputs outputs : List String)
  /-- `-h`, `-help` or `--help`. -/
  | help
  /-- An argument that starts with `-` but is no option. -/
  | unknown (arg : String)

/-- The command line, read left to right as OCaml's `Arg.parse` reads the driver's: `-o` turns the file arguments
after it into output files (the driver's `file_kind := Output`), so `IN -o A B` has the outputs `[A, B]`; a help
option or an unknown option stops the reading. -/
def parse_args (args : List String) : Request :=
  go false [] [] args
where
  go (output : Bool) (ins outs : List String) : List String → Request
    | [] => .run ins.reverse outs.reverse
    | a :: rest =>
      if a == "-o" then go true ins outs rest
      else if a == "-h" || a == "-help" || a == "--help" then .help
      else if a.startsWith "-" then .unknown a
      else if output then go output ins (a :: outs) rest
      else go output (a :: ins) outs rest

def usage : String := "usage: spectec-lean IN.json [-o OUT.lean]"

/-- The text of `-h`/`--help` (stdout). -/
def help_text : String :=
  usage ++ "\n" ++
  "Translates the IL that `spectec --lean-il-json` wrote into the Lean file that `spectec --lean` writes.\n" ++
  "Without -o the result goes to stdout; warnings and errors go to stderr.\n" ++
  "Exit codes: 0 ok; 1 translation error or IL JSON that cannot be used; 2 usage error, I/O error,\n" ++
  "  too many output files or an uncaught exception (as the OCaml driver).\n" ++
  "Environment: SPECTEC_ARGV0 (program name in \"uncaught exception\" lines, default spectec-lean),\n" ++
  "  SPECTEC_LEAN_TIMING (if set: the time of each phase on stderr)."

/-- The message of an I/O error as OCaml's `Sys_error` gives it, `<file>: <system message>` (e.g. `x.json: No such
file or directory`), when the error names a file and carries the system message (which Lean's runtime gives with a
lower-case first letter); otherwise Lean's own text. -/
def io_error_message (e : IO.Error) : String :=
  let with_file (fn details : String) : String :=
    if details.isEmpty then toString e else fn ++ ": " ++ details.capitalize
  match e with
  | .noFileOrDirectory fn _ details | .interrupted fn _ details
  | .inappropriateType (some fn) _ details | .invalidArgument (some fn) _ details
  | .permissionDenied (some fn) _ details | .resourceExhausted (some fn) _ details
  | .noSuchThing (some fn) _ details | .alreadyExists (some fn) _ details => with_file fn details
  | _ => toString e

/-- Elapsed milliseconds since `t0`, as text (for `$SPECTEC_LEAN_TIMING`). -/
def since (t0 : Nat) : IO String := do
  pure (toString ((← IO.monoMsNow) - t0) ++ " ms")

def run (argv0 : String) (args : List String) : IO UInt32 := do
  let timing := (← IO.getEnv "SPECTEC_LEAN_TIMING").isSome
  let report (what : String) (t0 : Nat) : IO Unit := do
    if timing then eprintln_flush ("spectec-lean: " ++ what ++ ": " ++ (← since t0))
  match parse_args args with
  | .help =>
    let out ← IO.getStdout
    out.putStr (help_text ++ "\n")
    out.flush
    pure 0
  | .unknown arg =>
    eprintln_flush (argv0 ++ ": unknown option '" ++ arg ++ "'.")
    eprintln_flush usage
    pure 2
  | .run [inp] odsts =>
    let t0 ← IO.monoMsNow
    let s ← match ← EIO.toBaseIO (IO.FS.readFile inp) with
      | .ok s => pure s
      | .error e =>
        eprintln_flush (io_error_message e)
        return 2
    report "read" t0
    let t1 ← IO.monoMsNow
    match SpecTec.Il.Json.input_of_string s with
    | .error e =>
      eprintln_flush (argv0 ++ ": " ++ inp ++ ": cannot decode the IL JSON: " ++ e)
      pure 1
    | .ok input =>
      report "decode" t1
      match check_hint_ids input.hint_ids with
      | some msg =>
        eprintln_flush (argv0 ++ ": " ++ inp ++ ": " ++ msg)
        pure 1
      | none =>
        let t2 ← IO.monoMsNow
        let (r, warnings) :=
          SpecTec.Backend.Lean.Backend.create_script input.script { print_notes := input.print_il_notes }
        -- OCaml prints the warnings while the backend runs: before the result is used or an error reported
        for w in warnings do
          SpecTec.Util.Error.print_warn w.at_ w.msg
        match r with
        | .error e => handle argv0 e
        | .ok lean_ast =>
          report "backend" t2
          let t3 ← IO.monoMsNow
          match SpecTec.Backend.Lean.Render.render_script_to_string lean_ast with
          | .error e => handle argv0 e
          | .ok lean_str =>
            report "render" t3
            let t4 ← IO.monoMsNow
            match odsts with
            | [] =>
              let out ← IO.getStdout
              out.putStr (lean_str ++ "\n")
              out.flush
            | [odst] =>
              match ← EIO.toBaseIO (IO.FS.writeFile odst lean_str) with
              | .ok () => pure ()
              | .error e =>
                eprintln_flush (io_error_message e)
                return 2
            | _ =>
              eprintln_flush "too many output file names"
              return 2
            report "write" t4
            pure 0
  | _ =>
    eprintln_flush usage
    pure 2

end SpecTec.LeanMain

/-- Entry point of the executable. -/
def main (args : List String) : IO UInt32 := do
  let argv0 := (← IO.getEnv "SPECTEC_ARGV0").getD "spectec-lean"
  SpecTec.LeanMain.run argv0 args
