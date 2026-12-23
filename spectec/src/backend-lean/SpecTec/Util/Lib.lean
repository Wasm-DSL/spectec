/-
Port of `spectec/src/util/lib.ml` / `lib.mli` ("Things that should be in the OCaml library..."): only the module
`NonEmptyList`, the part that spectec-lean uses (the rest of the port is pruned: see commit 5988846b5).

The OCaml sub-module `Lib.NonEmptyList` is the namespace `SpecTec.Util.Lib.NonEmptyList`, its type `t` is `T`.
`from_list_unsafe` is generic in the monad (`[Monad m] [MonadExcept Exn m]`, as in `Util/OCaml.lean`) and raises
exactly the OCaml exception, `Failure "NonEmptyList.from_list_unsafe: empty list"`.
-/
import SpecTec.Util.Error

namespace SpecTec.Util.Lib
open SpecTec.Util.Error

/-! ## `module NonEmptyList` -/

namespace NonEmptyList
variable {m : Type → Type} [Monad m] [MonadExcept Exn m] {α : Type}

/-- OCaml: `type 'a t = {head : 'a; tail : 'a list}` (no printer, neither in util nor in lean_ast.ml). Lean code may
build values directly as `⟨head, tail⟩` where OCaml calls `from_list_unsafe` on a literal non-empty list. -/
structure T (α : Type) where
  head : α
  tail : _root_.List α

/-- OCaml: `from_list_unsafe` (raises `Failure "NonEmptyList.from_list_unsafe: empty list"` on `[]`). -/
def from_list_unsafe (l : _root_.List α) : m (T α) :=
  match l with
  | [] => failwith "NonEmptyList.from_list_unsafe: empty list"
  | head :: tail => pure { head, tail }

def to_list (nel : T α) : _root_.List α := nel.head :: nel.tail

end NonEmptyList

end SpecTec.Util.Lib
