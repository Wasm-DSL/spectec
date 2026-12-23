/-
Termination support for recursive functions over the SpecTec ASTs (no OCaml counterpart).

The EL / IL / AL ASTs are mutual inductives that nest through `List`, `Option` and pairs. Functions over them are
written with well-founded recursion on `sizeOf`:

    mutual
    def subst_exp (s : Subst) : Exp → Exp
      | .mk it at_ note => .mk (subst_exp' s it) at_ (subst_typ s note)
    termination_by e => sizeOf e
    def subst_exp' (s : Subst) : Exp' → Exp'
      | .TupE es => .TupE (es.map (fun e => subst_exp s e))             -- lists: use List.map/flatMap/all/any/foldl/mapM...
      | .OptE eo => .OptE (match eo with | none => none | some e => some (subst_exp s e))   -- options: explicit match
      | .StrE efs => .StrE (efs.map (fun ef => (ef.1, subst_exp s ef.2)))  -- pairs: use projections, NOT `fun (a, e) =>`
      ...
    termination_by e => sizeOf e
    end

Lean's `wf_preprocess` machinery supplies `x ∈ xs` for the list combinators; the lemmas and the `decreasing_trivial`
extension below close the remaining goals for projections of pairs. Rules of thumb:
* destructuring lambdas (`fun (a, e) => …`, `fun ⟨a, e⟩ => …`) lose the membership fact: use `.1` / `.2`;
* `Option.map` / `Option.bind` have no `wf_preprocess` support: use `match`;
* `List.zip`, `List.iteri`-style index juggling, or recursion on freshly built terms need a manual `decreasing_by`,
  or (if the function is monadic) `partial_fixpoint` in `PartialM`.
-/
namespace SpecTec.Util.Wf

theorem sizeOf_fst_lt_of_mem {α β} [SizeOf α] [SizeOf β] {x : α × β} {xs : List (α × β)} (h : x ∈ xs) :
    sizeOf x.1 < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  cases x; simp at this ⊢; omega

theorem sizeOf_snd_lt_of_mem {α β} [SizeOf α] [SizeOf β] {x : α × β} {xs : List (α × β)} (h : x ∈ xs) :
    sizeOf x.2 < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  cases x; simp at this ⊢; omega

theorem sizeOf_lt_of_mem_array {α} [SizeOf α] {x : α} {xs : Array α} (h : x ∈ xs) : sizeOf x < sizeOf xs :=
  Array.sizeOf_lt_of_mem h

/-- For components of nested tuples (`x.2.1`, `x.2.2`, …): chain these with `omega` in a local `decreasing_by`
(`have := sizeOf_snd_lt x; have := sizeOf_fst_lt x.2; omega`). -/
theorem sizeOf_fst_lt {α β} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.1 < sizeOf x := by
  cases x; simp; omega
theorem sizeOf_snd_lt {α β} [SizeOf α] [SizeOf β] (x : α × β) : sizeOf x.2 < sizeOf x := by
  cases x; simp; omega

end SpecTec.Util.Wf

open SpecTec.Util.Wf in
macro_rules
  | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega))
open SpecTec.Util.Wf in
macro_rules
  | `(tactic| decreasing_trivial) => `(tactic| (have := sizeOf_fst_lt_of_mem ‹_ ∈ _›; omega))
