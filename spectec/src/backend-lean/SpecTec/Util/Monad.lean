/-
The effect monad of the stateful code of the port (no OCaml counterpart).

OCaml code in SpecTec uses two effects that matter for observable behaviour here:

* exceptions (`Util.Error.Error`, `Failure`, `Invalid_argument`, `assert false`, ...) → `Exn` (`Util/Error.lean`);
* global mutable state that is *never rolled back when an exception is caught* (the usage refs of the backend, ...)
  → an explicit state `σ`.

`ResultS σ α` (`σ → (Except Exn α × σ)`): because the exception layer sits *above* the state layer, `try … catch`
keeps the state changes made before the exception was thrown — exactly OCaml's behaviour for global `ref`s. Do NOT
use `StateT σ (Except Exn)` for code with catch sites: there a caught exception would roll the state back. Code that
can only raise (`Result`) is used from stateful code through the `MonadLift` instance below.
(The possibly non-terminating monads `PartialM` / `PartialS` of the full port are pruned: see commit 5988846b5.)
-/
import SpecTec.Util.Error

namespace SpecTec.Util.Monad
open SpecTec.Util.Error

/-- Total, stateful, may throw. State changes survive `try … catch`. -/
abbrev ResultS (σ : Type) := ExceptT Exn (StateM σ)

instance {σ : Type} : MonadLift Result (ResultS σ) := ⟨fun x => ExceptT.mk (pure x)⟩

/-- Run a stateful computation on a component of a bigger state (a lens given by `get`/`set`). -/
def ResultS.zoom {σ τ α : Type} (get : σ → τ) (set : τ → σ → σ) (x : ResultS τ α) : ResultS σ α :=
  ExceptT.mk (fun s => let (r, t) := x.run (get s); (r, set t s))

end SpecTec.Util.Monad
