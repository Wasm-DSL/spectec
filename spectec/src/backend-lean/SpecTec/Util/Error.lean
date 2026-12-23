/-
Port of `spectec/src/util/error.ml` / `error.mli`, plus the project-wide model of OCaml exceptions.

OCaml raises exceptions; the Lean port is pure, so every function that can raise lives in one of two monads:

* `Result α  := Except Exn α`            -- TOTAL code that may raise (structural / well-founded recursion);
* `PartialM α := ExceptT Exn Option α`   -- code that may raise OR fail to terminate. `Option` at the base gives the
                                            monad a bottom element, so general recursion can be written with
                                            `partial_fixpoint` (Lean then proves an unfolding equation and a fixpoint
                                            induction principle; no termination proof is needed). `none` is never
                                            produced by any primitive: it only denotes divergence.

`Result` lifts into `PartialM` automatically. Stateful code uses `ResultS σ` / `PartialS σ` from `Util/Monad.lean`
(exception layer ABOVE the state, so a caught exception keeps the state): never `StateT σ Result` / `StateT σ PartialM`.
TRAP: core Lean also lifts `Option` into `PartialM`/`PartialS`; a `none` bound there means divergence.
-/
import SpecTec.Util.Source

namespace SpecTec.Util.Error
open SpecTec.Util.Source

/-- The OCaml exceptions that can escape a SpecTec function.
`error` is `Util.Error.Error of region * string` (reported with exit code 1); the others are OCaml runtime exceptions
which the driver reports as "uncaught exception" (exit code 2). Module-specific exceptions used purely for local control
flow should be modelled as `Option` / dedicated result types by the module, or use `other`. -/
inductive Exn where
  | error (at_ : Region) (msg : String)
  | failure (msg : String)
  | invalid_argument (msg : String)
  | not_found
  | assert_failure (loc : String)
  | sys_error (msg : String)
  | other (name : String) (payload : String)
  deriving DecidableEq, Repr, Inhabited

abbrev Result := Except Exn
abbrev PartialM := ExceptT Exn Option

instance : MonadLift Result PartialM := ⟨fun x => ExceptT.mk (some x)⟩

/-- OCaml: `debug_errors` (constant `false`; the backtrace printing it guards is not ported). -/
def debug_errors : Bool := false

def string_of_error (at_ : Region) (msg : String) : String := string_of_region at_ ++ ": " ++ msg

/-- OCaml: `Error.error at category msg` (raises `Error (at, category ^ " error: " ^ msg)`). -/
def error [MonadExcept Exn m] (at_ : Region) (category msg : String) : m α :=
  throw (Exn.error at_ (category ++ " error: " ++ msg))

/-- OCaml: `failwith`. -/
def failwith [MonadExcept Exn m] (msg : String) : m α := throw (Exn.failure msg)
/-- OCaml: `invalid_arg`. -/
def invalid_arg [MonadExcept Exn m] (msg : String) : m α := throw (Exn.invalid_argument msg)
/-- OCaml: `assert false` (pass a short location hint such as `"elab.ml:123"`). -/
def assert_false [MonadExcept Exn m] (loc : String := "") : m α := throw (Exn.assert_failure loc)
/-- OCaml: `assert b`. -/
def assert_ [Monad m] [MonadExcept Exn m] (b : Bool) (loc : String := "") : m Unit :=
  if b then pure () else throw (Exn.assert_failure loc)

/-- OCaml: `Option.get` / `List.assoc` style lookups that raise `Not_found` / `Invalid_argument`. -/
def of_option [Monad m] [MonadExcept Exn m] (e : Exn) : Option α → m α
  | some a => pure a
  | none => throw e

/-- OCaml: `print_error at msg` (to stderr). -/
def print_error (at_ : Region) (msg : String) : IO Unit := IO.eprintln (string_of_error at_ msg)
/-- OCaml: `print_warn at msg` (to stderr). -/
def print_warn (at_ : Region) (msg : String) : IO Unit := IO.eprintln (string_of_error at_ ("warning: " ++ msg))

/-- OCaml's `%S`: `String.escaped` (byte-wise: `\"`, `\\`, `\n`, `\t`, `\r`, `\b`, printable ASCII as is, every other
BYTE as `\ddd`) between double quotes. Local copy of `OCaml.Str.escaped` (that module imports this one). -/
def ocaml_quote (s : String) : String :=
  let esc (b : UInt8) : String :=
    let n := b.toNat
    if n == 34 then "\\\"" else if n == 92 then "\\\\" else if n == 10 then "\\n" else if n == 9 then "\\t"
    else if n == 13 then "\\r" else if n == 8 then "\\b"
    else if 32 ≤ n && n ≤ 126 then String.singleton (Char.ofNat n)
    else String.ofList ['\\', Char.ofNat (48 + n / 100), Char.ofNat (48 + n / 10 % 10), Char.ofNat (48 + n % 10)]
  "\"" ++ String.join (s.toUTF8.toList.map esc) ++ "\""

/-- `Printexc.to_string exn`, i.e. the text after `"<argv0>: uncaught exception "` in the driver's last handler
(the last `with` arm of exe-spectec/main.ml; exit code 2, followed by a backtrace that is not reproduced). The driver does NOT use this for
`Error` (it prints `string_of_error`, exit 1) nor for `Sys_error` (it prints the message alone, exit 2).
`assert_failure`: OCaml prints `File "f.ml", line L, characters C-(C+6): Assertion failed`; the port only carries
a location hint, so this line is not byte-comparable. `other`: pass the name as OCaml prints it
(`"Stdlib.Exit"`, `"Division_by_zero"`, `"Z.Overflow"`, …). -/
def Exn.to_string : Exn → String
  | .error at_ msg => string_of_error at_ msg
  | .failure msg => "Failure(" ++ ocaml_quote msg ++ ")"
  | .invalid_argument msg => "Invalid_argument(" ++ ocaml_quote msg ++ ")"
  | .not_found => "Not_found"
  | .assert_failure loc => "Assert_failure(" ++ loc ++ ")"
  | .sys_error msg => "Sys_error(" ++ ocaml_quote msg ++ ")"
  | .other name payload => if payload.isEmpty then name else name ++ "(" ++ payload ++ ")"

example : ocaml_quote "a\"b\né" = "\"a\\\"b\\n\\195\\169\"" := by native_decide

/-! ## Sanity lemmas -/

theorem error_throws (at_ : Region) (cat msg : String) :
    (error at_ cat msg : Result α) = .error (.error at_ (cat ++ " error: " ++ msg)) := rfl

/-- Lifting a total computation into `PartialM` never diverges. -/
theorem lift_ne_none (x : Result α) : (liftM x : PartialM α).run ≠ none := by
  simp [liftM, monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk]

end SpecTec.Util.Error
