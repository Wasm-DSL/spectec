/-
The hint-id strings of the OCaml middle end and interpreter that the Lean backend tests for (no OCaml file: in the
OCaml each constant is defined in its own module, given in the doc comments). The strings are byte-exact.

These are copies, not shared with the OCaml: `spectec --lean-il-json` writes the OCaml values in the JSON's
`hint_ids` (`il_json.ml`), and `Main.lean` refuses a JSON whose values differ from these.
-/

namespace SpecTec.Middlend.Hintids

/-- OCaml: `Typefamilyremoval.projection_hint_id` (typefamilyremoval.ml:14). -/
def projection_hint_id : String := "tf_projection_func"

/-- OCaml: `Typefamilyremoval.type_family_hint_id` (typefamilyremoval.ml:17). -/
def type_family_hint_id : String := "type_family"

/-- OCaml: `Undep.wf_func_id` (undep.ml:36). -/
def wf_func_id : String := "wf-lemma-func"

/-- OCaml: `Undep.wf_rel_id` (undep.ml:37). -/
def wf_rel_id : String := "wf-lemma-rel"

/-- OCaml: `Deftorel.axiom_hint_id` (deftorel.ml:44). The Lean backend renders a `DecD` carrying this hint as an
`opaque` (backend.ml:1732, `get_top_level_construct_type`). -/
def axiom_hint_id : String := "axiom"

/-- OCaml: `Backend_interpreter.Interpreter.builtin_hint_id` (backend-interpreter/interpreter.ml:40). The Lean backend
renders a `DecD` carrying this hint as an `opaque` (backend.ml:1731, `get_top_level_construct_type`). -/
def builtin_hint_id : String := "builtin"

/-! ## Sanity lemmas -/

/-- The hint ids that the backend tests for are pairwise distinct (so a hint is never mistaken for another). -/
theorem hint_ids_distinct :
    [projection_hint_id, type_family_hint_id, wf_func_id, wf_rel_id, axiom_hint_id, builtin_hint_id].Nodup := by
  decide

end SpecTec.Middlend.Hintids
