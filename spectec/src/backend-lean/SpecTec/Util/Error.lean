/-
Port of `spectec/src/util/error.ml` / `error.mli`, plus the project-wide model of OCaml exceptions.

OCaml raises exceptions; the Lean port is pure, so every function that can raise returns `Result α := Except Exn α`
(TOTAL code: structural / well-founded recursion) or is generic in `[MonadExcept Exn m]`. Stateful code uses
`ResultS σ` from `Util/Monad.lean` (exception layer ABOVE the state, so a caught exception keeps the state): never
`StateT σ Result`.
-/
import SpecTec.Util.Source

namespace SpecTec.Util.Error
open SpecTec.Util.Source

/-- The OCaml exceptions that can escape a SpecTec function.
`error` is `Util.Error.Error of region * string` (reported with exit code 1); the others are OCaml runtime exceptions
which the driver reports as "uncaught exception" (exit code 2). Module-specific exceptions used purely for local control
flow are modelled as `Option` / dedicated result types by the module. -/
inductive Exn where
  | error (at_ : Region) (msg : String)
  | failure (msg : String)
  | invalid_argument (msg : String)
  | assert_failure (loc : String)

abbrev Result := Except Exn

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
`Error` (it prints `string_of_error`, exit 1).
`assert_failure`: OCaml prints `File "f.ml", line L, characters C-(C+6): Assertion failed`; the port only carries
a location hint, so this line is not byte-comparable. -/
def Exn.to_string : Exn → String
  | .error at_ msg => string_of_error at_ msg
  | .failure msg => "Failure(" ++ ocaml_quote msg ++ ")"
  | .invalid_argument msg => "Invalid_argument(" ++ ocaml_quote msg ++ ")"
  | .assert_failure loc => "Assert_failure(" ++ loc ++ ")"

end SpecTec.Util.Error
