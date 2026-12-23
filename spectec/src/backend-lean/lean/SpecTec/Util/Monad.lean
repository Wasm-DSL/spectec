/-
The effect monads of the port (no OCaml counterpart).

OCaml code in SpecTec uses three effects that matter for observable behaviour:

* exceptions (`Util.Error.Error`, `Failure`, `Not_found`, `assert false`, ...) → `Exn` (`Util/Error.lean`);
* global mutable state that is *never rolled back when an exception is caught* (the usage refs of the backend, the parser's
  `Id.vars`, per-pass tables, ...) → an explicit state `σ`;
* non-termination (elaboration, IL evaluation, some passes) → `Option` at the *base* of the monad stack (`none` = diverges),
  which is exactly the shape `partial_fixpoint` supports.

The four monads, from most to least constrained:

|                 | total                               | possibly non-terminating                  |
|-----------------|-------------------------------------|-------------------------------------------|
| no state        | `Result  α = Except Exn α`          | `PartialM  α = Option (Except Exn α)`     |
| state `σ`       | `ResultS σ α = σ → (Except Exn α × σ)` | `PartialS σ α = σ → Option (Except Exn α × σ)` |

Because the exception layer sits *above* the state layer, `try … catch` keeps the state changes made before the
exception was thrown — exactly OCaml's behaviour for global `ref`s. Do NOT use `StateT σ (Except Exn)`
for code with catch sites: there a caught exception would roll the state back.

Totality is visible in the type: a function in `Result`/`ResultS` is total by construction (structural or well-founded
recursion); code in `PartialM`/`PartialS` is defined with `partial_fixpoint` and comes with an unfolding equation and
a fixpoint-induction principle. Total code is used from partial code through the `MonadLift` instances below.
-/
import SpecTec.Util.Error

namespace SpecTec.Util.Monad
open SpecTec.Util.Error

/-- Total, stateful, may throw. State changes survive `try … catch`. -/
abbrev ResultS (σ : Type) := ExceptT Exn (StateM σ)

/-- Possibly non-terminating (`none`), stateful, may throw. State changes survive `try … catch`. -/
abbrev PartialS (σ : Type) := ExceptT Exn (StateT σ Option)

instance {σ : Type} : MonadLift Result (ResultS σ) := ⟨fun x => ExceptT.mk (pure x)⟩
instance {σ : Type} : MonadLift (ResultS σ) (PartialS σ) := ⟨fun x => ExceptT.mk (fun s => some (x.run s))⟩
instance {σ : Type} : MonadLift PartialM (PartialS σ) :=
  ⟨fun x => ExceptT.mk (fun s => match x.run with | some r => some (r, s) | none => none)⟩
instance {σ : Type} : MonadLift Result (PartialS σ) := ⟨fun x => ExceptT.mk (fun s => some (x, s))⟩

/-- Run a stateful computation on a component of a bigger state (a lens given by `get`/`set`). -/
def ResultS.zoom {σ τ α : Type} (get : σ → τ) (set : τ → σ → σ) (x : ResultS τ α) : ResultS σ α :=
  ExceptT.mk (fun s => let (r, t) := x.run (get s); (r, set t s))

def PartialS.zoom {σ τ α : Type} (get : σ → τ) (set : τ → σ → σ) (x : PartialS τ α) : PartialS σ α :=
  ExceptT.mk (fun s => match x.run (get s) with | some (r, t) => some (r, set t s) | none => none)

/-- Run to completion from an initial state. -/
def ResultS.run' {σ α : Type} (x : ResultS σ α) (s : σ) : Except Exn α × σ := x.run s
def PartialS.run' {σ α : Type} (x : PartialS σ α) (s : σ) : Option (Except Exn α × σ) := x.run s

/-- OCaml `try e with _ -> h` restricted to one exception shape: catch `Exn.error` only (`Util.Error.Error`). -/
def try_error {m : Type → Type} [Monad m] [MonadExcept Exn m] {α : Type} (x : m α) (h : Source.Region → String → m α) : m α :=
  tryCatch x fun
    | .error at_ msg => h at_ msg
    | e => throw e

/-! ## `partial_fixpoint` support

Core Lean has no monotonicity lemma for `tryCatch`, so a recursive call inside `try … catch` is rejected by
`partial_fixpoint` ("Could not prove … monotone … Cannot eliminate recursive call … enclosed in tryCatch").
The lemmas below fix that for `PartialM` and `PartialS σ` (`try … catch`, `tryCatch`, `try_error`; recursive calls
may occur in the body and in the handler). `x <|> y` around a recursive call
is NOT supported (and is a catch-all in these monads anyway): write `try x catch _ => y`.
Combinators that core supports out of the box: `bind`/do-notation, `if`/`match`,
`List.mapM`, `List.forM`, `List.foldlM`, `List.foldrM`, `List.filterM`, `List.anyM`, `List.allM`, `List.findM?`,
`List.findSomeM?`, `for … in` over lists/arrays/ranges, `Option.mapM`, `Option.bindM`, and the `Array` analogues.
NOT supported (rewrite with `mapM` + a pure post-processing step, or add a lemma here in the same style):
`List.filterMapM`, `List.zipWithM`, `List.mapIdxM`, `Option.forM`, `while` loops.
-/

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_tryCatch_exceptT {γ : Sort w} [PartialOrder γ] {m : Type u → Type v} [Monad m]
    [∀ α, PartialOrder (m α)] [MonoBind m] {ε α : Type u}
    (f : γ → ExceptT ε m α) (g : γ → ε → ExceptT ε m α)
    (hf : monotone f) (hg : monotone g) :
    monotone (fun x => tryCatch (f x) (g x)) := by
  intro x y hxy
  show ExceptT.tryCatch (f x) (g x) ⊑ ExceptT.tryCatch (f y) (g y)
  unfold ExceptT.tryCatch
  apply PartialOrder.rel_trans
  · apply MonoBind.bind_mono_left (m := m)
    exact hf x y hxy
  · apply MonoBind.bind_mono_right (m := m)
    intro r
    cases r
    · exact hg x y hxy _
    · apply PartialOrder.rel_refl

/-! The generic lemma above is the proof engine, but the `partial_fixpoint` monotonicity tactic cannot APPLY it: its
conclusion mentions the order through the local instance argument `[∀ α, PartialOrder (m α)]`, which `apply` cannot
infer from a goal at a concrete monad. The instances at the two partial
monads of the port can be applied. Any OTHER monad stack (`ReaderT ρ (PartialS σ)`, `StateT τ (PartialS σ)`, …) needs
its own copy of these four lemmas in the same style. -/

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_tryCatch_partialM {γ : Sort w} [PartialOrder γ] {α : Type}
    (f : γ → PartialM α) (g : γ → Exn → PartialM α) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => tryCatch (f x) (g x)) :=
  monotone_tryCatch_exceptT f g hf hg

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_tryCatch_partialS {γ : Sort w} [PartialOrder γ] {σ α : Type}
    (f : γ → PartialS σ α) (g : γ → Exn → PartialS σ α) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => tryCatch (f x) (g x)) :=
  monotone_tryCatch_exceptT f g hf hg

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_try_error_partialM {γ : Sort w} [PartialOrder γ] {α : Type}
    (f : γ → PartialM α) (g : γ → Source.Region → String → PartialM α) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => try_error (f x) (g x)) := by
  unfold try_error
  apply monotone_tryCatch_exceptT f _ hf
  intro x y hxy e
  cases e <;> first | exact hg x y hxy _ _ | exact PartialOrder.rel_refl

open Lean.Order in
@[partial_fixpoint_monotone]
theorem monotone_try_error_partialS {γ : Sort w} [PartialOrder γ] {σ α : Type}
    (f : γ → PartialS σ α) (g : γ → Source.Region → String → PartialS σ α) (hf : monotone f) (hg : monotone g) :
    monotone (fun x => try_error (f x) (g x)) := by
  unfold try_error
  apply monotone_tryCatch_exceptT f _ hf
  intro x y hxy e
  cases e <;> first | exact hg x y hxy _ _ | exact PartialOrder.rel_refl

open Lean.Order in
/-- Admissibility (for `partial_fixpoint_induct`) of "every successful run, from any state, satisfies `P`": the shape of
all invariants proved by fixpoint induction on a `PartialS σ` function (no OCaml counterpart). -/
theorem admissible_partialS {σ α : Type} (P : σ → Except Exn α → σ → Prop) :
    admissible (fun (g : PartialS σ α) => ∀ s r s', g.run.run s = some (r, s') → P s r s') := by
  show admissible (fun (g : σ → Option (Except Exn α × σ)) => ∀ s r s', g s = some (r, s') → P s r s')
  apply admissible_pi_apply (fun s (o : Option (Except Exn α × σ)) => ∀ r s', o = some (r, s') → P s r s')
  intro s
  apply admissible_pi
  intro r
  apply admissible_pi
  intro s'
  exact Option.admissible_eq_some _ _

/-! ## Sanity lemmas -/

/-- Lifted total code never diverges. -/
theorem lift_ne_none {σ α : Type} (x : ResultS σ α) (s : σ) :
    (liftM x : PartialS σ α).run.run s ≠ none := by
  simp [liftM, monadLift, MonadLift.monadLift, ExceptT.run, ExceptT.mk, StateT.run]

/-- A caught exception keeps the state changes made before the throw (OCaml global-`ref` semantics). -/
theorem tryCatch_keeps_state {σ α : Type} (f : σ → σ) (e : Exn) (h : Exn → ResultS σ α) (s : σ) :
    (tryCatch (do modify f; throw e : ResultS σ α) h).run s = (h e).run (f s) := by
  rfl

theorem zoom_id {σ α : Type} (x : ResultS σ α) : ResultS.zoom id (fun t _ => t) x = x := by
  rfl

end SpecTec.Util.Monad
