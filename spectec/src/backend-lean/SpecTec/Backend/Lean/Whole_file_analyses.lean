/-
Port of `spectec/src/backend-lean/whole_file_analyses.ml` (the whole-script pre-pass of the Lean backend: type-class
need inference, name tables, hint index, deriving categories).

Every OCaml top-level definition is ported or listed as NOT PORTED (clause order kept); sanity lemmas at the end.

Design (representation choices; behaviour, error text and effect order are the OCaml ones):
* All analyses are PURE or in `Result` (they can only raise): `Failure "CompE types don't match!"`, the `assert false`
  of `Il.Iter.iter (ListN _)`, and `Invalid_argument` of `List.combine` / `List.map2` / `List.for_all2` on malformed IL.
  No analysis diverges, so no `Partial*` monad is needed: the two fixpoints that are not structural
  (`analyze_typp_needs.fixpoint`, `gather_deriving_categories.fixpoint`) and the cycle-guarded `resolve` of
  `gather_alias_to_variant_map` are written by well-founded recursion with a measure proved to decrease (Tier 1, no
  fuel, no `partial`).  Measures: number of (def, TypP) pairs whose need is not yet recorded / number of shape ids not
  yet "bad" / number of alias names not yet visited.
* OCaml `List.assoc_opt` / `List.mem` / `List.mem_assoc` on strings are `List.lookup` / `List.contains` /
  `mem_assoc` (string equality coincides with `compare = 0`).  `List.sort_uniq String.compare` is `sort_uniq_string`
  (stable merge sort by byte order, then adjacent duplicates removed; Lean's `String` order is the code-point order,
  which for UTF-8 is the byte order).
* `Hint_index = Map.Make(String)` is `Std.TreeMap String (List Hint)` (ordered, so `ids_with_hint` iterates in the
  same order); the `Hashtbl` counters of `gather_colliding_relation_case_names` are `List.count` (the table is local
  and never iterated).
* `Il.Walk.collector` clients: the OCaml collectors have result type `string list`; the phase-2 (propagation)
  collector of `analyze_typp_needs` uses the result type `Sub typp_names` = `{l : List String // l ⊆ typp_names}`
  (no OCaml counterpart: it carries the invariant that propagation only ever returns the caller's own TypP names,
  which is what makes the fixpoint's termination measure provable without an induction over the whole traversal).
  The values computed are the OCaml ones; the OCaml `(@)` is `Sub.append`, whose underlying list is `l1 ++ l2`.
* `Il.Iter.Make(struct include Skip let visit_exp ... end)` with the captured `collected` ref
  (`gather_types_that_need_append_instances`): a visitor `Iter.Arg (ResultS (List String)) Unit`, the ref is the state.
  The OCaml polymorphic `e1.note.it <> e2.note.it` on `typ'` (it compares the regions inside the `id` phrases) is
  `!beq_typ' ..` (`Il.AstBEq`: OCaml's `=` incl. regions and IEEE float equality).
* The OCaml global `analysis : whole_script_analysis ref` is NOT a global: `analyze_whole_script` returns the record
  and backend functions take it as an argument.  `initial_analysis` is the initial value of the ref.
* `analyze_whole_script` fills the record right to left in the order of the TYPE declaration (OCaml evaluates the
  fields of a record expression that way), so when several analyses raise, the error is the OCaml one:
  deriving_categories, hints, colliding_relation_case_names, defs_needing_catchall, defs_needing_inhabited,
  defs_needing_beq, alias_to_variant_map, variant_type_names, types_needing_append_instances.
* Dead code kept (faithful port): `defs_needing_catchall` (nobody reads it, but it can still raise),
  `ids_with_hint`.
-/
import Std.Data.TreeMap
import SpecTec.Util.Source
import SpecTec.Util.Error
import SpecTec.Util.OCaml
import SpecTec.Util.Monad
import SpecTec.Util.Wf
import SpecTec.Il.Ast
import SpecTec.Il.AstBEq
import SpecTec.Il.Walk
import SpecTec.Il.Iter
import SpecTec.Middlend.Hintids

set_option linter.deprecated false
set_option linter.unusedVariables false   -- `h` of `match h :` is used only by the `decreasing_by` proofs
set_option linter.unusedSimpArgs false

namespace SpecTec.Backend.Lean.Whole_file_analyses
open SpecTec.Util.Source
open SpecTec.Util.Error
open SpecTec.Util.Monad
open SpecTec.Util.OCaml
open SpecTec.Il
open SpecTec.Il.Ast
open SpecTec.Middlend.Hintids

/-! ## Library helpers (no OCaml counterpart) -/

/-- `List.mem_assoc`. -/
def mem_assoc {β : Type} (a : String) (l : List (String × β)) : Bool := l.any (fun p => p.1 == a)

/-- Remove adjacent duplicates (the second half of `List.sort_uniq`). -/
def dedup_adj : List String → List String
  | [] => []
  | a :: l =>
    match dedup_adj l with
    | b :: t => if a == b then b :: t else a :: b :: t
    | [] => [a]

/-- OCaml: `List.sort_uniq String.compare`. -/
def sort_uniq_string (l : List String) : List String :=
  dedup_adj (l.mergeSort (fun a b => compare a b != .gt))

theorem dedup_adj_cons (a : String) (l : List String) :
    dedup_adj (a :: l) = (match dedup_adj l with
      | b :: t => if a == b then b :: t else a :: b :: t
      | [] => [a]) := rfl

/-- `dedup_adj` loses no element and adds none (no OCaml counterpart). -/
theorem mem_dedup_adj (l : List String) : ∀ x, x ∈ dedup_adj l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup_adj]
  | cons a l ih =>
    intro x
    rw [dedup_adj_cons]
    split
    · rename_i b t hbt
      have hb : b ∈ l := (ih b).mp (by rw [hbt]; simp)
      split
      · rename_i hab
        have : a = b := by simpa using hab
        subst this
        rw [← hbt, ih]; simp; intro h; subst h; exact hb
      · rw [← hbt] at *; simp [ih]
    · rename_i hn
      have : ∀ y, y ∉ l := fun y hy => by
        have := (ih y).mpr hy; rw [hn] at this; simp at this
      simp [this]

/-- `List.sort_uniq` keeps exactly the elements of its argument (no OCaml counterpart). -/
theorem mem_sort_uniq (x : String) (l : List String) : x ∈ sort_uniq_string l ↔ x ∈ l := by
  unfold sort_uniq_string
  rw [mem_dedup_adj]; simp

/-- A strictly smaller count: if `p ⇒ q` pointwise on `l` and some element satisfies `q` but not `p`
(no OCaml counterpart; the termination measures below are `countP`s). -/
theorem countP_lt_countP {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true → q a = true) (a0 : α) (ha0 : a0 ∈ l) (hq : q a0 = true) (hp : p a0 = false) :
    l.countP p < l.countP q := by
  induction l with
  | nil => simp at ha0
  | cons a l ih =>
    have hl : ∀ a ∈ l, p a = true → q a = true := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have ha := h a (List.mem_cons_self ..)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp ha0 with rfl | hm
    · have := List.countP_mono_left hl
      simp [hp, hq]; omega
    · have := ih hl hm
      by_cases hpa : p a = true
      · simp [hpa, ha hpa]; omega
      · simp [hpa]; split <;> omega

/-- `List.lookup` finds only keys of the list (no OCaml counterpart). -/
theorem lookup_mem_keys {β : Type} (l : List (String × β)) (k : String) (v : β)
    (h : l.lookup k = some v) : k ∈ l.map (·.1) := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    by_cases hk : k == a
    · have := beq_iff_eq.mp hk; subst this; simp
    · simp [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

/-! ## Helpers -/

/-- OCaml: `flatten_defs` (whole_file_analyses.ml:54): replaces each `RecD ds` by `flatten_defs ds` (nested). -/
def flatten_defs : List Def → List Def
  | [] => []
  | d :: ds =>
    (match d with
     | ⟨.RecD defs, _⟩ => flatten_defs defs
     | _ => [d]) ++ flatten_defs ds
termination_by il => sizeOf il
decreasing_by
  all_goals simp_wf
  all_goals (try omega)

/-- OCaml: `map_over_decs il f` (:64): `(id.it, f …)` for every `DecD` of `flatten_defs il`, in order. -/
def map_over_decs {α : Type} (il : Script)
    (f : Ident → List Param → Typ → List Clause → α) : List (String × α) :=
  (flatten_defs il).filterMap (fun (def_ : Def) => match def_.it with
    | .DecD id params typ clauses => some (id.it, f id params typ clauses)
    | _ => none)

/-- `map_over_decs` for a raising / effectful `f` (no OCaml counterpart: the OCaml `f` of
`gather_defs_needing_catchall` raises `Invalid_argument`; `List.filter_map` applies it in list order). -/
def map_over_decsM {m : Type → Type} [Monad m] {α : Type} (il : Script)
    (f : Ident → List Param → Typ → List Clause → m α) : m (List (String × α)) :=
  (flatten_defs il).filterMapM (fun (def_ : Def) => match def_.it with
    | .DecD id params typ clauses => do
      let r ← f id params typ clauses
      pure (some (id.it, r))
    | _ => pure none)

/-- OCaml: `map_over_rels il f` (:82): `(id.it, f …)` for every `RelD` of `flatten_defs il`, in order. -/
def map_over_rels {α : Type} (il : Script)
    (f : Ident → List Param → Mixop → Typ → List Rule → α) : List (String × α) :=
  (flatten_defs il).filterMap (fun (def_ : Def) => match def_.it with
    | .RelD id params mixop typ rules => some (id.it, f id params mixop typ rules)
    | _ => none)

/-! ## Two-phase TypP-need analysis -/

/-- OCaml: the local type `def_body` of `analyze_typp_needs` (:125): a generic function's body. -/
inductive DefBody where
  | ClauseBody (clauses : List Clause)
  | RuleBody (rules : List Rule)

/-- OCaml: `typp_names_of` (:113): the TypP names of a parameter list. -/
def typp_names_of (params : List Param) : List String :=
  params.filterMap (fun p => match p.it with
    | .TypP id => some id.it
    | _ => none)

/-- OCaml: `collect_body` (:129): `List.concat_map (Il.Walk.collect_clause c) clauses` (clauses in list order),
generic in the result type of the collector (`cat` is the OCaml `List.concat`). -/
def collect_body {m : Type → Type} [Monad m] {α : Type} (c : Walk.Collector m α) (cat : List α → α) :
    DefBody → m α
  | .ClauseBody clauses => do
    let rs ← clauses.mapM (fun cl => Walk.collect_clause c cl)
    pure (cat rs)
  | .RuleBody rules => do
    let rs ← rules.mapM (fun r => Walk.collect_rule c r)
    pure (cat rs)

/-- Lists of TypP names drawn from `S` (no OCaml counterpart; see the file header). -/
abbrev Sub (S : List String) : Type := { l : List String // ∀ x ∈ l, x ∈ S }

def Sub.empty (S : List String) : Sub S := ⟨[], by simp⟩

def Sub.append {S : List String} (a b : Sub S) : Sub S :=
  ⟨a.1 ++ b.1, by
    intro x hx
    cases List.mem_append.mp hx with
    | inl h => exact a.2 x h
    | inr h => exact b.2 x h⟩

/-- `List.concat` on `Sub S` (its underlying list is `List.flatten` of the underlying lists). -/
def Sub.flatten {S : List String} (ls : List (Sub S)) : Sub S :=
  ⟨(ls.map (fun l => l.1)).flatten, by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hl
    exact s.2 x hxl⟩

/-- OCaml: `make_direct_collector typp_names` (:161): the phase-1 collector.  `detect` is the caller-supplied
pattern. -/
def make_direct_collector (detect : List String → Exp → List String) (typp_names : List String) :
    Walk.Collector Id (List String) :=
  { Walk.base_collector (m := Id) [] (· ++ ·) with
    collect_exp := fun e => (detect typp_names e, true) }

/-- OCaml: `propagate_callee` (:217): the TypP names of the caller that the call `callee(args)` forces to need the
type class.  `params_map` is the OCaml `params_map` (phase 0); `needs_map` the currently known needs.
`List.combine` raises `Invalid_argument "List.combine"` when the callee's TypP count differs from the call's TypA
count (even when the callee needs nothing). -/
def propagate_callee (params_map : List (String × List Param)) (typp_names : List String)
    (needs_map : List (String × List String)) (callee_name : String) (args : List Arg) :
    Result (List String) :=
  match params_map.lookup callee_name with
  | none => pure []                                            -- callee not a DecD/RelD we know about
  | some callee_params =>
    let callee_typps : List String := typp_names_of callee_params
    let type_args : List Typ :=
      args.filterMap (fun a => match a.it with
        | .TypA t => some t
        | _ => none)
    let callee_needs : List String := (needs_map.lookup callee_name).getD []
    do
      let pairs ← Lst.combine callee_typps type_args
      pure (pairs.filterMap (fun p =>
        if !(callee_needs.contains p.1) then none              -- callee doesn't need [TC] for this TypP slot
        else match p.2.it with
          | .VarT xi [] => if typp_names.contains xi.it then some xi.it else none
          | _ => none))

/-- `propagate_callee` only returns the caller's own TypP names (the guard `List.mem xi.it typp_names`). -/
theorem propagate_callee_mem (pm : List (String × List Param)) (typp_names : List String)
    (nm : List (String × List String)) (callee : String) (args : List Arg) (l : List String)
    (h : propagate_callee pm typp_names nm callee args = .ok l) : ∀ x ∈ l, x ∈ typp_names := by
  intro x hx
  unfold propagate_callee at h
  split at h
  · cases h; simp at hx
  · rename_i cp _
    revert h
    generalize typp_names_of cp = a
    generalize List.filterMap _ args = b
    intro h
    cases hc : Lst.combine a b (m := Result) with
    | error e => simp [hc, bind, Except.bind] at h
    | ok pairs =>
      simp [hc, bind, Except.bind, pure, Except.pure] at h
      subst h
      obtain ⟨p, _, hp2⟩ := List.mem_filterMap.mp hx
      split at hp2
      · split at hp2
        · split at hp2
          · rename_i hc2; cases hp2; exact hc2
          · simp at hp2
        · simp at hp2
      · simp at hp2

/-- `propagate_callee` with the invariant `l ⊆ typp_names` in its type (no OCaml counterpart). -/
def propagate_callee_sub (pm : List (String × List Param)) (typp_names : List String)
    (nm : List (String × List String)) (callee : String) (args : List Arg) : Result (Sub typp_names) :=
  match h : propagate_callee pm typp_names nm callee args with
  | .ok l => pure ⟨l, propagate_callee_mem pm typp_names nm callee args l h⟩
  | .error e => throw e

/-- OCaml: `make_propagation_collector` (:267): propagate needs through `CallE` edges and `RulePr` edges (both hooks
answer `(found, true)`: traversal continues into sub-expressions / sub-premises). -/
def make_propagation_collector (params_map : List (String × List Param)) (typp_names : List String)
    (needs_map : List (String × List String)) : Walk.Collector Result (Sub typp_names) :=
  { Walk.base_collector (m := Result) (Sub.empty typp_names) Sub.append with
    collect_exp := fun e => do
      let found ← (match e.it with
        | .CallE callee_id args => propagate_callee_sub params_map typp_names needs_map callee_id.it args
        | _ => pure (Sub.empty typp_names))
      pure (found, true)
    collect_prem := fun p => do
      let found ← (match p.it with
        | .RulePr callee_id args _mixop _exp =>
          propagate_callee_sub params_map typp_names needs_map callee_id.it args
        | _ => pure (Sub.empty typp_names))
      pure (found, true) }

/-- OCaml: one iteration of the `fold_left` body of `one_step` (:299-326), on the state `(acc, any_changed)`:
a Gauss-Seidel step, a function that gains a need makes it immediately visible to the functions after it. -/
def one_step_def (params_map : List (String × List Param)) (st : List (String × List String) × Bool)
    (d : String × (List Param × DefBody)) : Result (List (String × List String) × Bool) :=
  match st, d with
  | (acc, any_changed), (name, (params, body)) =>
    let typp_names : List String := typp_names_of params
    if typp_names = [] then pure (acc, any_changed)
    else do
      let c := make_propagation_collector params_map typp_names acc
      let new_needs : List String := sort_uniq_string (← collect_body c Sub.flatten body).1
      let current : List String := (acc.lookup name).getD []
      let additions : List String := new_needs.filter (fun x => !(current.contains x))
      if additions = [] then pure (acc, any_changed)
      else
        let merged : List String := sort_uniq_string (current ++ additions)
        let updated : List (String × List String) :=
          if mem_assoc name acc then
            acc.map (fun p => if p.1 == name then (p.1, merged) else (p.1, p.2))
          else
            (name, merged) :: acc
        pure (updated, true)

/-- OCaml: `one_step` (:299). -/
def one_step (decs : List (String × (List Param × DefBody))) (params_map : List (String × List Param))
    (needs_map : List (String × List String)) : Result (List (String × List String) × Bool) :=
  decs.foldlM (one_step_def params_map) (needs_map, false)

/-- Does the need map record `x` for `n` (first match of `List.assoc_opt`)? (no OCaml counterpart) -/
def has_need (m : List (String × List String)) (n x : String) : Bool := ((m.lookup n).getD []).contains x

/-- All (def name, TypP name) pairs of `decs` (no OCaml counterpart: the universe of needs). -/
def potential (decs : List (String × (List Param × DefBody))) : List (String × String) :=
  decs.flatMap (fun d => (typp_names_of d.2.1).map (fun x => (d.1, x)))

/-- Termination measure of `fixpoint`: the number of pairs of `potential decs` that are not yet recorded. -/
def measure_needs (decs : List (String × (List Param × DefBody))) (m : List (String × List String)) : Nat :=
  (potential decs).countP (fun p => !(has_need m p.1 p.2))

/-! ### Termination of `fixpoint` (no OCaml counterpart)

`one_step` can only add needs to a function from its own TypP names (the type `Sub typp_names` of the propagation
collector), so every step that reports a change records a new pair of the finite set `potential decs`. -/

theorem mem_assoc_iff {β : Type} (a : String) (l : List (String × β)) :
    mem_assoc a l = true ↔ ∃ v, l.lookup a = some v := by
  induction l with
  | nil => simp [mem_assoc, List.lookup]
  | cons p l ih =>
    obtain ⟨k, b⟩ := p
    simp only [mem_assoc, List.any_cons] at ih ⊢
    rw [List.lookup_cons]
    by_cases hk : a == k
    · have h1 := beq_iff_eq.mp hk; subst h1; simp
    · have hk' : ¬ (k == a) = true := fun h => hk (by rw [beq_iff_eq] at h ⊢; exact h.symm)
      have hk'' : (k == a) = false := by simpa using hk'
      have hk3 : (a == k) = false := by simpa using hk
      simp only [hk'', hk3, Bool.false_or]
      exact ih

theorem lookup_map_set {β : Type} (name : String) (merged : β) (l : List (String × β)) (k : String) :
    (l.map (fun p => if p.1 == name then (p.1, merged) else (p.1, p.2))).lookup k =
      (l.lookup k).map (fun v => if k == name then merged else v) := by
  induction l with
  | nil => simp [List.lookup]
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    by_cases hk : k == a
    · have h1 := beq_iff_eq.mp hk; subst h1
      by_cases hak : k == name <;> simp [hak]
    · have hk' : (k == a) = false := by simpa using hk
      by_cases han : (a == name) = true
      · rw [if_pos han]; simp only [hk']; exact ih
      · rw [if_neg han]; simp only [hk']; exact ih

/-- The effect of the update of `one_step_def` on the lookups. -/
theorem update_lookup (acc : List (String × List String)) (name : String) (merged : List String) :
    let updated := if mem_assoc name acc then
        acc.map (fun p => if p.1 == name then (p.1, merged) else (p.1, p.2))
      else (name, merged) :: acc
    updated.lookup name = some merged ∧ ∀ k, k ≠ name → updated.lookup k = acc.lookup k := by
  intro updated
  by_cases hm : mem_assoc name acc = true
  · obtain ⟨v, hv⟩ := (mem_assoc_iff _ _).mp hm
    simp only [updated, hm, ite_true, lookup_map_set]
    refine ⟨by simp [hv], fun k hk => ?_⟩
    have : (k == name) = false := by simpa using hk
    cases h : acc.lookup k <;> simp [this]
  · simp only [updated, hm, ite_false]
    refine ⟨by simp [List.lookup_cons], fun k hk => ?_⟩
    have : (k == name) = false := by simpa using hk
    simp [List.lookup_cons, this]

theorem update_measure (decs : List (String × (List Param × DefBody))) (name : String) (params : List Param)
    (body : DefBody) (hd : (name, (params, body)) ∈ decs) (acc : List (String × List String))
    (merged : List String) (x : String)
    (hsup : ∀ y ∈ (acc.lookup name).getD [], y ∈ merged) (hx : x ∈ merged)
    (hxn : x ∉ (acc.lookup name).getD []) (hxt : x ∈ typp_names_of params) :
    measure_needs decs (if mem_assoc name acc then
        acc.map (fun p => if p.1 == name then (p.1, merged) else (p.1, p.2))
      else (name, merged) :: acc) < measure_needs decs acc := by
  obtain ⟨hlook, hother⟩ := update_lookup acc name merged
  generalize (if mem_assoc name acc then
        acc.map (fun p => if p.1 == name then (p.1, merged) else (p.1, p.2))
      else (name, merged) :: acc) = U at hlook hother ⊢
  unfold measure_needs
  apply countP_lt_countP (a0 := (name, x))
  · intro pr _ hp
    simp only [has_need, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hp ⊢
    intro hacc
    apply hp
    by_cases hn : pr.1 = name
    · rw [hn] at hacc ⊢
      rw [hlook]
      exact hsup _ hacc
    · rw [hother _ hn]; exact hacc
  · unfold potential
    exact List.mem_flatMap.mpr ⟨(name, (params, body)), hd, List.mem_map.mpr ⟨x, hxt, rfl⟩⟩
  · simpa [has_need] using hxn
  · simp [has_need, hlook, hx]


/-- One step of the fold: no change, or a strict decrease of the measure. -/
theorem one_step_def_dec (decs : List (String × (List Param × DefBody))) (pm : List (String × List Param))
    (acc acc' : List (String × List String)) (ch ch' : Bool) (d : String × (List Param × DefBody))
    (hd : d ∈ decs) (h : one_step_def pm (acc, ch) d = .ok (acc', ch')) :
    (acc' = acc ∧ ch' = ch) ∨ (ch' = true ∧ measure_needs decs acc' < measure_needs decs acc) := by
  obtain ⟨name, params, body⟩ := d
  unfold one_step_def at h
  simp only at h
  by_cases htn : typp_names_of params = []
  · simp [htn, pure, Except.pure] at h
    left; exact ⟨h.1.symm, h.2.symm⟩
  · rw [if_neg htn] at h
    generalize hc : collect_body (make_propagation_collector pm (typp_names_of params) acc) Sub.flatten body = r at h
    cases r with
    | error e => simp [bind, Except.bind] at h
    | ok r =>
      simp only [bind, Except.bind, pure, Except.pure] at h
      generalize hadd : List.filter (fun x => !((List.lookup name acc).getD []).contains x) (sort_uniq_string r.val) = adds at h
      by_cases hne : adds = []
      · rw [if_pos hne] at h
        cases h; left; exact ⟨rfl, rfl⟩
      · rw [if_neg hne] at h
        cases h
        right
        refine ⟨rfl, ?_⟩
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil adds hne
        rw [← hadd] at hx
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        have hxr : x ∈ r.val := (mem_sort_uniq _ _).mp hx1
        have hxt := r.2 x hxr
        apply update_measure decs name params body hd acc _ x
        · intro y hy; rw [mem_sort_uniq]; exact List.mem_append_left _ hy
        · rw [mem_sort_uniq]; apply List.mem_append_right; rw [← hadd]; exact hx
        · intro hxc; simp [hxc] at hx2
        · exact hxt


/-- The invariant of the fold of `one_step`: the measure never grows, and a reported change is a strict decrease. -/
def StepRel (decs : List (String × (List Param × DefBody))) (s t : List (String × List String) × Bool) : Prop :=
  measure_needs decs t.1 ≤ measure_needs decs s.1 ∧
    (t.2 = true → s.2 = true ∨ measure_needs decs t.1 < measure_needs decs s.1)

theorem StepRel.refl (decs) (s) : StepRel decs s s := ⟨Nat.le_refl _, fun h => Or.inl h⟩

theorem StepRel.trans {decs} {s t u} (h1 : StepRel decs s t) (h2 : StepRel decs t u) : StepRel decs s u := by
  obtain ⟨a1, b1⟩ := h1
  obtain ⟨a2, b2⟩ := h2
  refine ⟨Nat.le_trans a2 a1, fun hu => ?_⟩
  rcases b2 hu with ht | hlt
  · rcases b1 ht with hs | hlt'
    · exact Or.inl hs
    · exact Or.inr (Nat.lt_of_le_of_lt a2 hlt')
  · exact Or.inr (Nat.lt_of_lt_of_le hlt a1)

theorem one_step_def_rel (decs : List (String × (List Param × DefBody))) (pm : List (String × List Param))
    (s t : List (String × List String) × Bool) (d : String × (List Param × DefBody)) (hd : d ∈ decs)
    (h : one_step_def pm s d = .ok t) : StepRel decs s t := by
  obtain ⟨acc, ch⟩ := s
  obtain ⟨acc', ch'⟩ := t
  rcases one_step_def_dec decs pm acc acc' ch ch' d hd h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; exact StepRel.refl _ _
  · exact ⟨Nat.le_of_lt h2, fun _ => Or.inr h2⟩

theorem foldlM_one_step_rel (decs : List (String × (List Param × DefBody))) (pm : List (String × List Param)) :
    ∀ (l : List (String × (List Param × DefBody))), (∀ d ∈ l, d ∈ decs) →
    ∀ (init res : List (String × List String) × Bool),
      l.foldlM (one_step_def pm) init = .ok res → StepRel decs init res := by
  intro l
  induction l with
  | nil =>
    intro _ init res h
    simp only [List.foldlM, pure, Except.pure] at h
    cases h; exact StepRel.refl _ _
  | cons d l ih =>
    intro hl init res h
    simp only [List.foldlM] at h
    cases hs : one_step_def pm init d with
    | error e => simp [hs, bind, Except.bind] at h
    | ok s =>
      simp only [hs, bind, Except.bind] at h
      exact (one_step_def_rel decs pm init s d (hl d (List.mem_cons_self ..)) hs).trans
        (ih (fun d' hd' => hl d' (List.mem_cons_of_mem _ hd')) s res h)

/-- Strict decrease of the measure along a changing `one_step`. -/
theorem one_step_decreases (decs : List (String × (List Param × DefBody)))
    (params_map : List (String × List Param)) (needs_map nm' : List (String × List String))
    (h : one_step decs params_map needs_map = .ok (nm', true)) :
    measure_needs decs nm' < measure_needs decs needs_map := by
  have := foldlM_one_step_rel decs params_map decs (fun _ h => h) (needs_map, false) (nm', true) h
  rcases this.2 rfl with h1 | h1
  · exact absurd h1 (by simp)
  · exact h1

/-- OCaml: `fixpoint` (:330): repeat `one_step` until no function gains a new need.  Terminates because every step
that reports a change records at least one new (def, TypP) pair of the finite set `potential decs`
(`one_step_decreases`). -/
def fixpoint (decs : List (String × (List Param × DefBody))) (params_map : List (String × List Param))
    (needs_map : List (String × List String)) : Result (List (String × List String)) :=
  match h : one_step decs params_map needs_map with
  | .ok (map', true) => fixpoint decs params_map map'
  | .ok (map', false) => pure map'
  | .error e => throw e
termination_by measure_needs decs needs_map
decreasing_by exact one_step_decreases decs params_map needs_map map' h

/-- OCaml: `analyze_typp_needs il ~detect` (:106): for every function (`DecD` and `RelD`) with TypP parameters, the
TypP names that need a type class (`detect` finds the direct needs, propagation through `CallE` / `RulePr` adds the
rest).  Result: the least fixpoint.  `detect typp_names e` is OCaml's `detect ~typp_names e`. -/
def analyze_typp_needs (il : Script) (detect : List String → Exp → List String) :
    Result (List (String × List String)) :=
  -- every DecD (as ClauseBody) then every RelD (as RuleBody), with their params
  let decs : List (String × (List Param × DefBody)) :=
    map_over_decs il (fun _id params _typ clauses => (params, DefBody.ClauseBody clauses))
    ++ map_over_rels il (fun _id params _mixop _typ rules => (params, DefBody.RuleBody rules))
  -- phase 0: callee name -> param list
  let params_map : List (String × List Param) := decs.map (fun d => (d.1, d.2.1))
  -- phase 1: direct needs
  let initial_map : List (String × List String) :=
    decs.filterMap (fun d =>
      let typp_names : List String := typp_names_of d.2.1
      if typp_names = [] then none
      else
        let c := make_direct_collector detect typp_names
        let found : List String := sort_uniq_string (Id.run (collect_body c List.flatten d.2.2))
        if found = [] then none else some (d.1, found))
  -- phase 2
  fixpoint decs params_map initial_map

/-- OCaml: `gather_defs_needing_beq` (:345): `[BEq X]` binders.  Fires on `MemE` and `CmpE (EqOp | NeOp)` whose
(left) operand has the bare type `VarT X` with `X` a TypP of the function. -/
def gather_defs_needing_beq (il : Script) : Result (List (String × List String)) :=
  analyze_typp_needs il (fun typp_names e =>
    match e.it with
    | .MemE e1 _
    | .CmpE (.bool .EqOp) _ e1 _
    | .CmpE (.bool .NeOp) _ e1 _ =>
      (match e1.note.it with
       | .VarT id [] => if typp_names.contains id.it then [id.it] else []
       | _ => [])
    | _ => [])

/-- OCaml: `gather_defs_needing_inhabited` (:366): `[Inhabited X]` binders.  Fires on `IdxE (l, _)` with
`l.note = IterT (VarT X, _)`, `X` a TypP of the function. -/
def gather_defs_needing_inhabited (il : Script) : Result (List (String × List String)) :=
  analyze_typp_needs il (fun typp_names e =>
    match e.it with
    | .IdxE list_e _ =>
      (match list_e.note.it with
       | .IterT ⟨.VarT id [], _⟩ _ => if typp_names.contains id.it then [id.it] else []
       | _ => [])
    | _ => [])

/-! ## Name tables -/

/-- OCaml: `gather_variant_type_names` (:383): the ids of `TypD`s whose single instance is a `VariantT`. -/
def gather_variant_type_names (il : Script) : List String :=
  (flatten_defs il).filterMap (fun (def_ : Def) => match def_.it with
    | .TypD id _ [⟨.InstD _ _ ⟨.VariantT _, _⟩, _⟩] => some id.it
    | _ => none)

/-- OCaml: `resolve` of `gather_alias_to_variant_map` (:432): follow the alias chain to a variant, with a
visited-list cycle guard.  Terminates: every recursive call visits a new alias key
(measure: the keys not visited yet). -/
def resolve_alias (raw_aliases : List (String × String)) (variant_names : List String)
    (name : String) (visited : List String) : Option String :=
  if h1 : visited.contains name = true then none                -- cycle guard
  else if variant_names.contains name then some name           -- reached a variant root
  else match h2 : raw_aliases.lookup name with
    | some underlying => resolve_alias raw_aliases variant_names underlying (name :: visited)
    | none => none                                              -- dead end
termination_by (raw_aliases.map (·.1)).countP (fun k => !(visited.contains k))
decreasing_by
  apply countP_lt_countP (a0 := name)
  · intro a _ ha; simp at ha ⊢; exact ha.2
  · exact lookup_mem_keys _ _ _ h2
  · simpa using h1
  · simp

/-- OCaml: `gather_alias_to_variant_map` (:405): non-parametric aliases that transitively resolve to a variant.
Only TOP-LEVEL defs are scanned (`il`, not `flatten_defs il`). -/
def gather_alias_to_variant_map (il : Script) (variant_names : List String) : List (String × String) :=
  let raw_aliases : List (String × String) :=
    il.filterMap (fun (def_ : Def) => match def_.it with
      | .TypD alias_id _ [⟨.InstD _ _ ⟨.AliasT ⟨.VarT underlying_id [], _⟩, _⟩, _⟩] =>
        some (alias_id.it, underlying_id.it)
      | _ => none)
  (raw_aliases.map (·.1)).filterMap (fun alias_name =>
    match resolve_alias raw_aliases variant_names alias_name [] with
    | some variant_name => some (alias_name, variant_name)
    | none => none)

/-- OCaml: `gather_type_family_type_names` (:455; the result only feeds the dead catch-all analysis). -/
def gather_type_family_type_names (il : Script) : List String :=
  let hint_id := type_family_hint_id
  (flatten_defs il).filterMap (fun (def_ : Def) => match def_.it with
    | .HintD ⟨.TypH id hints, _⟩ =>
      if hints.any (fun h => h.hintid.it == hint_id) then some id.it else none
    | _ => none)

/-- OCaml: `gather_projection_func_names` (:469). -/
def gather_projection_func_names (il : Script) : List String :=
  let hint_id := projection_hint_id
  (flatten_defs il).filterMap (fun (def_ : Def) => match def_.it with
    | .HintD ⟨.DecH id hints, _⟩ =>
      if hints.any (fun h => h.hintid.it == hint_id) then some id.it else none
    | _ => none)

mutual
/-- OCaml: `is_tf_typ` of `gather_defs_needing_catchall` (:494): `VarT` in the type-family set, `IterT`, or a `TupT`
containing one. -/
def is_tf_typ (tf_names : List String) : Typ → Bool
  | ⟨.VarT id _, _⟩ => tf_names.contains id.it
  | ⟨.IterT t' _, _⟩ => is_tf_typ tf_names t'
  | ⟨.TupT xts, _⟩ => is_tf_typs tf_names xts
  | _ => false
termination_by t => sizeOf t
/-- The `List.exists (fun (_, t') -> is_tf_typ t') xts` of `is_tf_typ` (no OCaml counterpart). -/
def is_tf_typs (tf_names : List String) : List (Ident × Typ) → Bool
  | [] => false
  | (_, t') :: xts => is_tf_typ tf_names t' || is_tf_typs tf_names xts
termination_by xts => sizeOf xts
end

/-- OCaml: `is_decon` of `gather_defs_needing_catchall` (:502; mirrors backend.ml's `is_deconstruction`). -/
def is_decon : Arg → Bool
  | ⟨.ExpA ⟨.VarE _, _, _⟩, _⟩ | ⟨.TypA ⟨.VarT _ _, _⟩, _⟩ | ⟨.DefA _, _⟩ => false
  | ⟨.ExpA _, _⟩ | ⟨.TypA _, _⟩ => true
  | _ => false

/-- OCaml: `check` of `gather_defs_needing_catchall` (:508-538); raises `Invalid_argument` from `List.map2` /
`List.for_all2` when clause arguments and parameters disagree in length. -/
def check_catchall (proj_names tf_names : List String) (name : String) (params : List Param)
    (clauses : List Clause) : Result Bool :=
  -- (c) skip projection functions generated by the type-family-removal pass
  if proj_names.contains name then pure false
  -- Rocq: requires > 1 param and at least one ExpP has a type-family type
  else if params.length ≤ 1 then pure false
  else if !(params.any (fun p => match p.it with | .ExpP _ t => is_tf_typ tf_names t | _ => false)) then
    pure false
  else do
    let n := params.length
    -- (b) which param positions are ever destructured across all clauses
    let ever_decon ← clauses.foldlM (fun acc clause => match clause.it with
      | .DefD _ args _ _ => Lst.map2 (· || ·) acc (args.map is_decon)) (List.replicate n false)
    if !(ever_decon.any id) then pure false
    else
      -- (d) is the last clause already an all-pass-through wildcard arm?
      match clauses.reverse with
      | [] => pure false
      | last :: _ =>
        match last.it with
        | .DefD _ last_args _ _ => do
          let last_is_catchall ← Lst.for_all2 (fun decon arg => !decon || !(is_decon arg)) ever_decon last_args
          pure (!last_is_catchall)

/-- OCaml: `gather_defs_needing_catchall` (:486): DEAD in the OCaml (no reader of the result), but it still runs
and can raise `Invalid_argument`. -/
def gather_defs_needing_catchall (il : Script) (proj_names : List String) : Result (List String) :=
  let tf_names := gather_type_family_type_names il
  if tf_names = [] then pure []
  else do
    let rs ← map_over_decsM il (fun id params _typ clauses => check_catchall proj_names tf_names id.it params clauses)
    pure (rs.filterMap (fun p => if p.2 then some p.1 else none))

/-- OCaml: the visitor of `gather_types_that_need_append_instances` (:549): `Il.Iter.Skip` with `visit_exp` on
`CompE`; the `collected` ref is the state. -/
def append_visitor : SpecTec.Il.Iter.Arg (ResultS (List String)) Unit :=
  { SpecTec.Il.Iter.Skip (ResultS (List String)) with
    visit_exp := fun (e : Exp) =>
      match e.it with
      | .CompE e1 e2 =>
        if !(beq_typ' e1.note.it e2.note.it) then failwith "CompE types don't match!"
        else
          (match e1.note.it with
           | .VarT id [] => modify (fun (collected : List String) => id.it :: collected)   -- e.g. "store"
           | _ => pure ())
      | _ => pure () }

/-- OCaml: `gather_types_that_need_append_instances` (:547): the types `X` with a `CompE` over two `X`-typed
operands.  Raises `Failure "CompE types don't match!"` on `CompE` operands whose notes differ (region-sensitive),
and the `assert false` of `Il.Iter.iter (ListN _)`. -/
def gather_types_that_need_append_instances (il : Script) : Result (List String) :=
  match (il.forM (fun d => SpecTec.Il.Iter.def_ append_visitor d)).run.run [] with
  | (.ok (), collected) => pure (sort_uniq_string collected)
  | (.error e, _) => throw e

/-- OCaml: `gather_relation_case_groups` (:575): for each `mutual` block (`RecD`) the rule ids of the `RelD`s
inside it; a standalone `RelD` is its own singleton group. -/
def gather_relation_case_groups (il : Script) : List (List (String × List String)) :=
  let relation_cases (id : Ident) (rules : List Rule) : String × List String :=
    (id.it, rules.map (fun (r : Rule) => match r.it with | .RuleD rid _ _ _ _ => rid.it))
  il.flatMap (fun (def_ : Def) => match def_.it with
    | .RelD id _ _ _ rules => [[relation_cases id rules]]
    | .RecD defs =>
      let group := defs.flatMap (fun (d : Def) => match d.it with
        | .RelD id _ _ _ rules => [relation_cases id rules]
        | _ => [])
      if group = [] then [] else [group]
    | _ => [])

/-- OCaml: `gather_colliding_relation_case_names` (:625): per relation, its own rule ids that occur more than once
in its `mutual` group.  (The OCaml `Hashtbl` of counts is `List.count`.) -/
def gather_colliding_relation_case_names (il : Script) : List (String × List String) :=
  (gather_relation_case_groups il).flatMap (fun (group : List (String × List String)) =>
    let all_case_names := group.flatMap (fun p => p.2)
    group.filterMap (fun p =>
      let colliding := p.2.filter (fun n => all_case_names.count n > 1)
      if colliding = [] then none else some (p.1, colliding)))

/-! ## Generic hint index -/

namespace Hint_index

/-- OCaml: `type t = hint list StringMap.t` (hints in declaration order, per id). -/
abbrev t : Type := Std.TreeMap String (List Hint)

/-- OCaml: `empty`. -/
def empty : t := {}

/-- OCaml: `add_many target_id hints index` (`StringMap.update`: `existing @ hints`). -/
def add_many (target_id : String) (hints : List Hint) (index : t) : t :=
  match index.get? target_id with
  | none => index.insert target_id hints
  | some existing => index.insert target_id (existing ++ hints)

/-- OCaml: `hints_of index target_id`: every hint attached to `target_id`, in declaration order. -/
def hints_of (index : t) (target_id : String) : List Hint := (index.get? target_id).getD []

/-- OCaml: `get_hint index ~hint_id target_id`. -/
def get_hint (index : t) (hint_id : String) (target_id : String) : Option Hint :=
  (hints_of index target_id).find? (fun (h : Hint) => h.hintid.it == hint_id)

/-- OCaml: `has_hint index ~hint_id target_id`. -/
def has_hint (index : t) (hint_id : String) (target_id : String) : Bool :=
  (get_hint index hint_id target_id).isSome

/-- OCaml: `ids_with_hint index hint_id` (unused in the OCaml): ids carrying a hint with that hintid, sorted. -/
def ids_with_hint (index : t) (hint_id : String) : List String :=
  sort_uniq_string (index.foldl (fun acc id hints =>
    if hints.any (fun (h : Hint) => h.hintid.it == hint_id) then id :: acc else acc) [])

end Hint_index

/-- OCaml: `gather_hints` (:728): index every `HintD` (also inside `RecD`) by the id it was declared against
(`RuleH` by its RULE id). -/
def gather_hints (il : Script) : Hint_index.t :=
  (flatten_defs il).foldl (fun index (def_ : Def) => match def_.it with
    | .HintD ⟨.TypH id hints, _⟩
    | .HintD ⟨.RelH id hints, _⟩
    | .HintD ⟨.DecH id hints, _⟩
    | .HintD ⟨.GramH id hints, _⟩ => Hint_index.add_many id.it hints index
    | .HintD ⟨.RuleH _rel_id rule_id hints, _⟩ => Hint_index.add_many rule_id.it hints index
    | _ => index) Hint_index.empty

/-! ## Deriving-clause classification -/

/-- OCaml: `type deriving_category` (:766). -/
inductive Deriving_category where
  | RelationCategory
  | PlainDataCategory
  | PolymorphicDataCategory
  | SelfNestedDataCategory
  | MutualGroupDataCategory
  deriving DecidableEq, Repr, Inhabited

mutual
/-- OCaml: `typ_nests_self_ref` (:811): a self reference under an `IterT` or under a `VarT` with type arguments. -/
def typ_nests_self_ref (parent_id : String) (under_wrapper : Bool) : Typ → Bool
  | ⟨.VarT id [], _⟩ => under_wrapper && id.it == parent_id
  | ⟨.VarT id args, _⟩ =>
    (under_wrapper && id.it == parent_id) || args_nest_self_ref parent_id args
  | ⟨.IterT t' _, _⟩ => typ_nests_self_ref parent_id true t'
  | ⟨.TupT id_typ_list, _⟩ => typs_nest_self_ref parent_id under_wrapper id_typ_list
  | ⟨.BoolT, _⟩ | ⟨.NumT _, _⟩ | ⟨.TextT, _⟩ => false
termination_by t => sizeOf t
/-- `List.exists (fun a -> match a.it with TypA typ -> typ_nests_self_ref parent_id true typ | _ -> false) args`
(no OCaml counterpart: the list traversal). -/
def args_nest_self_ref (parent_id : String) : List Arg → Bool
  | [] => false
  | ⟨.TypA typ, _⟩ :: args => typ_nests_self_ref parent_id true typ || args_nest_self_ref parent_id args
  | _ :: args => args_nest_self_ref parent_id args
termination_by args => sizeOf args
/-- `List.exists (fun (_, typ) -> typ_nests_self_ref parent_id under_wrapper typ) id_typ_list` (no OCaml
counterpart). -/
def typs_nest_self_ref (parent_id : String) (under_wrapper : Bool) : List (Ident × Typ) → Bool
  | [] => false
  | (_, typ) :: rest =>
    typ_nests_self_ref parent_id under_wrapper typ || typs_nest_self_ref parent_id under_wrapper rest
termination_by l => sizeOf l
end

mutual
/-- OCaml: `typ_refs_any` (:828): whether `t` references any id in `bad`. -/
def typ_refs_any (bad : List String) : Typ → Bool
  | ⟨.VarT id args, _⟩ => bad.contains id.it || args_refs_any bad args
  | ⟨.IterT t' _, _⟩ => typ_refs_any bad t'
  | ⟨.TupT id_typ_list, _⟩ => typs_refs_any bad id_typ_list
  | ⟨.BoolT, _⟩ | ⟨.NumT _, _⟩ | ⟨.TextT, _⟩ => false
termination_by t => sizeOf t
/-- The `List.exists` over the type arguments of `typ_refs_any` (no OCaml counterpart). -/
def args_refs_any (bad : List String) : List Arg → Bool
  | [] => false
  | ⟨.TypA typ, _⟩ :: args => typ_refs_any bad typ || args_refs_any bad args
  | _ :: args => args_refs_any bad args
termination_by args => sizeOf args
/-- The `List.exists` over the components of a `TupT` of `typ_refs_any` (no OCaml counterpart). -/
def typs_refs_any (bad : List String) : List (Ident × Typ) → Bool
  | [] => false
  | (_, typ) :: rest => typ_refs_any bad typ || typs_refs_any bad rest
termination_by l => sizeOf l
end

/-- OCaml: `type deriving_shape` (:850). -/
inductive Deriving_shape where
  | ShapeVariant (ts : List Typcase)
  | ShapeStruct (ts : List Typfield)
  | ShapeAlias (t : Typ)
  | ShapeRelation

/-- OCaml: `field_typs_of_shape` (:856). -/
def field_typs_of_shape : Deriving_shape → List Typ
  | .ShapeVariant ts => ts.map (fun tc => tc.2.1.1)
  | .ShapeStruct ts => ts.map (fun tf => tf.2.1.1)
  | .ShapeAlias t => [t]
  | .ShapeRelation => []

/-- OCaml: `shape_of_def` (:884): `None` for anything that does not participate (`DecD`, `GramD`, `HintD`, wf-lemma
`RelD`, multi-instance `TypD`). -/
def shape_of_def (hints : Hint_index.t) (def_ : Def) : Option (String × List Quant × Deriving_shape) :=
  match def_.it with
  | .TypD id params [⟨.InstD _ _ ⟨.VariantT ts, _⟩, _⟩] => some (id.it, params, .ShapeVariant ts)
  | .TypD id params [⟨.InstD _ _ ⟨.StructT ts, _⟩, _⟩] => some (id.it, params, .ShapeStruct ts)
  | .TypD id params [⟨.InstD _ _ ⟨.AliasT t, _⟩, _⟩] => some (id.it, params, .ShapeAlias t)
  | .RelD id params _ _ _ =>
    if !(Hint_index.has_hint hints wf_rel_id id.it || Hint_index.has_hint hints wf_func_id id.it)
    then some (id.it, params, .ShapeRelation)
    else none
  | _ => none

/-- OCaml: `gather_mutual_group_data_ids` (:913): every VariantT/StructT id of a top-level `RecD` (HintD members
stripped, more than one member left) all of whose members have a recognised shape. -/
def gather_mutual_group_data_ids (il : Script) (hints : Hint_index.t) : List String :=
  il.flatMap (fun (def_ : Def) => match def_.it with
    | .RecD defs =>
      let defs := defs.filter (fun (d : Def) => match d.it with | .HintD _ => false | _ => true)
      let shapes := defs.filterMap (shape_of_def hints)
      if shapes.length = defs.length && defs.length > 1 then
        shapes.filterMap (fun p => match p.2.2 with
          | .ShapeVariant _ | .ShapeStruct _ => some p.1
          | .ShapeAlias _ | .ShapeRelation => none)
      else []
    | _ => [])

/-- The `additions` of one round of `gather_deriving_categories.fixpoint` (:953): the shape ids not yet bad whose
field types reference a bad id. -/
def deriving_additions (shapes : List (String × List Quant × Deriving_shape)) (bad : List String) :
    List String :=
  shapes.filterMap (fun s =>
    if bad.contains s.1 then none
    else match s.2.2 with
      | .ShapeRelation => none
      | .ShapeVariant _ | .ShapeStruct _ | .ShapeAlias _ =>
        if (field_typs_of_shape s.2.2).any (typ_refs_any bad) then some s.1 else none)

/-- The additions are shape ids that are not bad yet (no OCaml counterpart). -/
theorem deriving_additions_mem (shapes : List (String × List Quant × Deriving_shape)) (bad : List String)
    (a : String) (h : a ∈ deriving_additions shapes bad) :
    a ∈ shapes.map (·.1) ∧ bad.contains a = false := by
  unfold deriving_additions at h
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.mp h
  split at hsa
  · simp at hsa
  · rename_i hb
    split at hsa
    · simp at hsa
    · split at hsa
      · cases hsa
        exact ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hb⟩
      · simp at hsa
    · split at hsa
      · cases hsa
        exact ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hb⟩
      · simp at hsa
    · split at hsa
      · cases hsa
        exact ⟨List.mem_map.mpr ⟨s, hs, rfl⟩, by simpa using hb⟩
      · simp at hsa

/-- OCaml: `fixpoint` of `gather_deriving_categories` (:953).  Terminates: every round adds a shape id that was not
bad (measure: the shape ids not yet bad). -/
def deriving_fixpoint (shapes : List (String × List Quant × Deriving_shape)) (bad : List String) :
    List String :=
  if h : deriving_additions shapes bad = [] then bad
  else deriving_fixpoint shapes (sort_uniq_string (bad ++ deriving_additions shapes bad))
termination_by (shapes.map (·.1)).countP (fun id => !(bad.contains id))
decreasing_by
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨hm, hb⟩ := deriving_additions_mem shapes bad a0 ha0
  apply countP_lt_countP (a0 := a0)
  · intro a _ ha
    simp only [Bool.not_eq_true'] at ha ⊢
    simp only [Bool.eq_false_iff, ne_eq, List.contains_iff_mem, mem_sort_uniq, List.mem_append] at ha ⊢
    exact fun hh => ha (Or.inl hh)
  · exact hm
  · simpa using hb
  · simp [mem_sort_uniq, ha0]

/-- OCaml: `gather_deriving_categories` (:936): classify every top-level VariantT/StructT/RelD id.  Precedence:
mutual group > bad (self-nested or referencing a bad type) > polymorphic > plain; aliases take part in the fixpoint
but get no category. -/
def gather_deriving_categories (il : Script) : List (String × Deriving_category) :=
  let hints := gather_hints il
  let shapes : List (String × List Quant × Deriving_shape) :=
    (flatten_defs il).filterMap (shape_of_def hints)
  let mutual_group_data_ids := gather_mutual_group_data_ids il hints
  let is_self_nested (s : String × List Quant × Deriving_shape) : Bool :=
    (field_typs_of_shape s.2.2).any (typ_nests_self_ref s.1 false)
  let initial_bad : List String :=
    sort_uniq_string (shapes.filterMap (fun s => match s.2.2 with
      | .ShapeRelation | .ShapeAlias _ => none
      | .ShapeVariant _ | .ShapeStruct _ =>
        if is_self_nested s || mutual_group_data_ids.contains s.1 then some s.1 else none))
  let bad_set := deriving_fixpoint shapes initial_bad
  shapes.filterMap (fun s =>
    let category : Option Deriving_category := match s.2.2 with
      | .ShapeAlias _ => none
      | .ShapeRelation => some .RelationCategory
      | .ShapeVariant _ | .ShapeStruct _ =>
        some (if mutual_group_data_ids.contains s.1 then .MutualGroupDataCategory
              else if bad_set.contains s.1 then .SelfNestedDataCategory
              else if s.2.1 != [] then .PolymorphicDataCategory
              else .PlainDataCategory)
    category.map (fun c => (s.1, c)))

/-! ## The whole-script analysis -/

/-- OCaml: `type whole_script_analysis` (:982): the result of the whole-script pre-pass, consumed by the code
generation of `backend.ml`. -/
structure Whole_script_analysis where
  types_needing_append_instances : List String
  variant_type_names : List String
  /-- alias type names → the variant they resolve to, e.g. `[("Inn", "addrtype"); ("Fnn", "numtype")]` -/
  alias_to_variant_map : List (String × String)
  /-- function names → TypP names that need `[BEq X]` -/
  defs_needing_beq : List (String × List String)
  /-- function names → TypP names that need `[Inhabited X]` -/
  defs_needing_inhabited : List (String × List String)
  /-- DEAD in the OCaml: names of functions that would need a `| _ => Inhabited.default` arm -/
  defs_needing_catchall : List String
  /-- relation id → its rule-case ids that collide with a same-named case of a sibling relation in the same
  `mutual` block -/
  colliding_relation_case_names : List (String × List String)
  /-- every hint of the script, indexed by the id it was declared against -/
  hints : Hint_index.t
  /-- every top-level VariantT/StructT/RelD id → its deriving category -/
  deriving_categories : List (String × Deriving_category)

/-- OCaml: `analyze_whole_script` (:1035).  The record fields are evaluated right to left in the order of the type
declaration (OCaml's record-expression order), which decides which exception is raised when several analyses
raise. -/
def analyze_whole_script (il : Script) : Result Whole_script_analysis := do
  let variant_type_names : List String := gather_variant_type_names il
  let deriving_categories := gather_deriving_categories il
  let hints := gather_hints il
  let colliding_relation_case_names := gather_colliding_relation_case_names il
  let proj_names := gather_projection_func_names il
  let defs_needing_catchall ← gather_defs_needing_catchall il proj_names
  let defs_needing_inhabited ← gather_defs_needing_inhabited il
  let defs_needing_beq ← gather_defs_needing_beq il
  let alias_to_variant_map := gather_alias_to_variant_map il variant_type_names
  let types_needing_append_instances ← gather_types_that_need_append_instances il
  pure { types_needing_append_instances, variant_type_names, alias_to_variant_map, defs_needing_beq,
         defs_needing_inhabited, defs_needing_catchall, colliding_relation_case_names, hints,
         deriving_categories }

/-- The initial value of OCaml's global `analysis` ref (:1054); the port has no global (see the file header). -/
def initial_analysis : Whole_script_analysis where
  types_needing_append_instances := []
  variant_type_names := []
  alias_to_variant_map := []
  defs_needing_beq := []
  defs_needing_inhabited := []
  defs_needing_catchall := []
  colliding_relation_case_names := []
  hints := Hint_index.empty
  deriving_categories := []

-- NOT PORTED: `let analysis : whole_script_analysis ref` (global mutable cell, written by `Backend.create_script`):
-- the analysis is passed explicitly (see the file header); `initial_analysis` is its initial value.

/-! ## Sanity lemmas -/

/-- `flatten_defs` removes every `RecD` wrapper (no OCaml counterpart). -/
theorem flatten_defs_not_rec : ∀ (il : List Def) (d : Def), d ∈ flatten_defs il → ∀ ds, d.it ≠ .RecD ds := by
  intro il
  induction il using flatten_defs.induct with
  | case1 => intro d hd; simp [flatten_defs] at hd
  | case2 d ds ihd ihds =>
    intro x hx ds'
    obtain ⟨it, at_⟩ := d
    cases it with
    | RecD defs =>
      simp only [flatten_defs, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ihd x hx ds'
      · exact ihds x hx ds'
    | _ =>
      simp only [flatten_defs, List.mem_append] at hx
      rcases hx with hx | hx
      · simp at hx; subst hx; simp [Def.it]
      · exact ihds x hx ds'

/-- Without `RecD`, `flatten_defs` is the identity. -/
theorem flatten_defs_of_nonrec (il : List Def) (h : ∀ d ∈ il, ∀ ds, d.it ≠ .RecD ds) :
    flatten_defs il = il := by
  induction il with
  | nil => simp [flatten_defs]
  | cons d ds ih =>
    obtain ⟨it, at_⟩ := d
    have hd := h ⟨it, at_⟩ (List.mem_cons_self ..)
    have hds := ih (fun d hd' => h d (List.mem_cons_of_mem _ hd'))
    cases it with
    | RecD defs => exact absurd rfl (hd defs)
    | _ => simp only [flatten_defs, hds]; rfl

/-- A resolved alias lands on a variant type name. -/
theorem resolve_alias_mem (raw : List (String × String)) (vn : List String) :
    ∀ (name : String) (visited : List String) (v : String), resolve_alias raw vn name visited = some v → v ∈ vn := by
  intro name visited
  induction name, visited using resolve_alias.induct raw vn with
  | case1 name visited h => intro v hv; rw [resolve_alias, dif_pos h] at hv; simp at hv
  | case2 name visited h1 h2 =>
    intro v hv
    rw [resolve_alias, dif_neg h1, if_pos h2] at hv
    cases hv; exact List.contains_iff_mem.mp h2
  | case3 name visited h1 h2 u hl ih =>
    intro v hv
    rw [resolve_alias, dif_neg h1, if_neg h2] at hv
    split at hv
    · rename_i u' heq
      rw [hl] at heq; cases heq
      exact ih v hv
    · rename_i heq; rw [hl] at heq; cases heq
  | case4 name visited h1 h2 hl =>
    intro v hv
    rw [resolve_alias, dif_neg h1, if_neg h2] at hv
    split at hv
    · rename_i u' heq; rw [hl] at heq; cases heq
    · simp at hv

/-- Every value of the alias map is a variant type name. -/
theorem gather_alias_to_variant_map_mem (il : Script) (vn : List String) :
    ∀ p ∈ gather_alias_to_variant_map il vn, p.2 ∈ vn := by
  intro p hp
  unfold gather_alias_to_variant_map at hp
  obtain ⟨a, _, ha⟩ := List.mem_filterMap.mp hp
  split at ha
  · rename_i v hv
    cases ha
    exact resolve_alias_mem _ _ _ _ _ hv
  · simp at ha

/-- The fixpoint keeps the initial bad set. -/
theorem deriving_fixpoint_mono (shapes : List (String × List Quant × Deriving_shape)) :
    ∀ bad x, x ∈ bad → x ∈ deriving_fixpoint shapes bad := by
  intro bad
  induction bad using deriving_fixpoint.induct shapes with
  | case1 b h => intro x hx; rw [deriving_fixpoint]; simp [h, hx]
  | case2 b h ih =>
    intro x hx
    rw [deriving_fixpoint]; simp only [h, dite_false]
    apply ih
    rw [mem_sort_uniq]; exact List.mem_append_left _ hx

/-- The result of `deriving_fixpoint` is closed: no shape adds a further bad id. -/
theorem deriving_fixpoint_closed (shapes : List (String × List Quant × Deriving_shape)) :
    ∀ bad, deriving_additions shapes (deriving_fixpoint shapes bad) = [] := by
  intro bad
  induction bad using deriving_fixpoint.induct shapes with
  | case1 b h => rw [deriving_fixpoint]; simp [h]
  | case2 b h ih => rw [deriving_fixpoint]; simp only [h, dite_false]; exact ih

/-- Without type-family hints the (dead) catch-all analysis is empty and cannot raise. -/
theorem gather_defs_needing_catchall_no_tf (il : Script) (proj : List String)
    (h : gather_type_family_type_names il = []) : gather_defs_needing_catchall il proj = .ok [] := by
  simp [gather_defs_needing_catchall, h, pure, Except.pure]

/-- A wf-lemma relation has no deriving shape (so it never gets a `deriving` clause). -/
theorem shape_of_def_wf (hints : Hint_index.t) (id : Ident) (ps : List Param) (m : Mixop) (t : Typ)
    (rs : List Rule) (at_ : Region) (h : Hint_index.has_hint hints wf_rel_id id.it = true) :
    shape_of_def hints ⟨.RelD id ps m t rs, at_⟩ = none := by
  simp [shape_of_def, Def.it, h]

/-- No functions, no needs. -/
theorem analyze_typp_needs_nil (detect : List String → Exp → List String) :
    analyze_typp_needs [] detect = .ok [] := by
  simp [analyze_typp_needs, map_over_decs, map_over_rels, flatten_defs, fixpoint, one_step, pure, Except.pure]

/-- The empty index has no hints. -/
theorem Hint_index.hints_of_empty (id : String) : Hint_index.hints_of Hint_index.empty id = [] := by
  simp [Hint_index.hints_of, Hint_index.empty]

/-- `add_many` appends to the hints of the id (declaration order). -/
theorem Hint_index.hints_of_add_many (id : String) (hs : List Hint) (idx : Hint_index.t) :
    Hint_index.hints_of (Hint_index.add_many id hs idx) id = Hint_index.hints_of idx id ++ hs := by
  unfold Hint_index.add_many Hint_index.hints_of
  cases h : idx.get? id <;> simp [h]

/-- No hint in the empty index. -/
theorem Hint_index.has_hint_empty (h id : String) : Hint_index.has_hint Hint_index.empty h id = false := by
  simp [Hint_index.has_hint, Hint_index.get_hint, Hint_index.hints_of_empty]

/-- The hint index of the empty script. -/
theorem gather_hints_nil : gather_hints [] = Hint_index.empty := by
  simp [gather_hints, flatten_defs]

/-- The deriving categories of the empty script. -/
theorem gather_deriving_categories_nil : gather_deriving_categories [] = [] := by
  simp [gather_deriving_categories, gather_hints_nil, flatten_defs, gather_mutual_group_data_ids,
    deriving_fixpoint, deriving_additions, sort_uniq_string, dedup_adj]

example : sort_uniq_string ["b", "a", "b", "c", "a"] = ["a", "b", "c"] := by native_decide

end SpecTec.Backend.Lean.Whole_file_analyses
