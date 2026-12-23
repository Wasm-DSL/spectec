/-
Port of `spectec/src/backend-lean/lean_builder.ml`: smart constructors and the fixed prologue commands of the generated
Lean files.

Pure data; every OCaml top-level value has a counterpart of the same name. The commented-out
`write__abbrev` at the end of lean_builder.ml is dead code and not ported.

Deviations: `NonEmptyList.from_list_unsafe [x; ...]` applied to a non-empty literal list (it cannot fail) is the
structure literal `⟨x, [...]⟩`. The two long OCaml comments of `rat_to_nat` and `splice` are abridged.
-/
import SpecTec.Util.Lib
import SpecTec.Backend.Lean.Lean_ast

namespace SpecTec.Backend.Lean.Lean_builder
open SpecTec.Backend.Lean.Lean_ast

/-- OCaml `empty_modifier`. -/
def empty_modifier : Decl_modifier := {
  comment := none
  visibility := none
  noncomputable_ := false
  unsafe_ := false
  recursion_modifer := none
}

/-- OCaml `simple_lambda param body`: `fun param => body`. -/
def simple_lambda (param : Ident) (body : Term) : Term :=
  .Lambda ⟨.Ident_FB param, []⟩ body

/-- OCaml `opaque_def`: the proof `by first | exact Inhabited.default | intros ; assumption`. -/
def opaque_def : Term :=
  .By [
    .TacticFirst [
      [.TacticExact (.DotProj (.Ident "Inhabited") (.Ident "default"))],
      [.TacticIntros [], .TacticAssumption]
    ]
  ]

/-- OCaml `rat_to_nat`:
`def rat_to_nat (r : Rat) : Nat := (r.num.tdiv (Int.ofNat r.den)).toNat`
(`Int.tdiv` = truncation toward zero, the semantics of SpecTec's `$()` cast; `Int.toNat` clamps negatives to 0; core
only, no imports needed; the name is referenced by hand proofs of the generated files). -/
def rat_to_nat : Command :=
  .Def (.DefAsgn empty_modifier "rat_to_nat"
    ([ .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "r", []⟩ (.Ident "Rat")) ],
     some (.Ident "Nat"))
    (.DotProj
      (.FunApp
        (.DotProj (.DotProj (.Ident "r") (.Ident "num")) (.Ident "tdiv"))
        ⟨.Term (.FunApp (.Ident "Int.ofNat") ⟨.Term (.DotProj (.Ident "r") (.Ident "den")), []⟩), []⟩)
      (.Ident "toNat")))

/-- OCaml `list_ap`: `def List.ap (fs : List (α → β)) (xs : List α) : List β := List.zipWith (· ·) fs xs` -/
def list_ap : Command :=
  .Def (.DefAsgn empty_modifier "List.ap"
    ([ .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "fs", []⟩
         (.FunApp (.Ident "List") ⟨.Term (.FunType (.Ident "α") (.Ident "β")), []⟩)),
       .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "xs", []⟩
         (.FunApp (.Ident "List") ⟨.Term (.Ident "α"), []⟩)) ],
     some (.FunApp (.Ident "List") ⟨.Term (.Ident "β"), []⟩))
    (.FunApp
      (.FunApp (.DotProj (.Ident "List") (.Ident "zipWith")) ⟨.Term .AnonymousApp, []⟩)
      ⟨.Term (.Ident "fs"), [.Term (.Ident "xs")]⟩))

/-- OCaml `option_ap`: `def Option.ap (f : Option (α → β)) (x : Option α) : Option β := f.bind (fun f => x.map f)` -/
def option_ap : Command :=
  .Def (.DefAsgn empty_modifier "Option.ap"
    ([ .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "f", []⟩
         (.FunApp (.Ident "Option") ⟨.Term (.FunType (.Ident "α") (.Ident "β")), []⟩)),
       .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "x", []⟩
         (.FunApp (.Ident "Option") ⟨.Term (.Ident "α"), []⟩)) ],
     some (.FunApp (.Ident "Option") ⟨.Term (.Ident "β"), []⟩))
    (.FunApp
      (.DotProj (.Ident "f") (.Ident "bind"))
      ⟨.Term (.Lambda ⟨.Ident_FB "f", []⟩
        (.FunApp (.DotProj (.Ident "x") (.Ident "map")) ⟨.Term (.Ident "f"), []⟩)), []⟩))

/-- OCaml `splice`:
```
def splice (orig : List α) (payload : List α) (insertion_index : Nat) : List α :=
  let capped_insertion_index := Min.min insertion_index (orig.length)
  let capped_payload_length := Min.min payload.length (orig.length - capped_insertion_index)
  ((orig.take capped_insertion_index) ++ (payload.take capped_payload_length))
    ++ (orig.drop (capped_insertion_index + capped_payload_length))
```
(backs the `SliceSeg` path-update translation: clamps the insertion point and the payload length against the real
length of `orig`; `Min.min` is qualified because spec files may compile to a top-level `def min`). -/
def splice : Command :=
  .Def (.DefAsgn empty_modifier "splice"
    ([ .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "orig", []⟩
         (.FunApp (.Ident "List") ⟨.Term (.Ident "α"), []⟩)),
       .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "payload", []⟩
         (.FunApp (.Ident "List") ⟨.Term (.Ident "α"), []⟩)),
       .BracketedBinder (.ExplicitParam ⟨.Ident_IOH "insertion_index", []⟩ (.Ident "Nat")) ],
     some (.FunApp (.Ident "List") ⟨.Term (.Ident "α"), []⟩))
    (.Let [] (.LetPatDecl {
        pat := .Ident "capped_insertion_index"
        type_ := none
        value := .FunApp (.DotProj (.Ident "Min") (.Ident "min")) ⟨
          .Term (.Ident "insertion_index"),
          [.Term (.DotProj (.Ident "orig") (.Ident "length"))]⟩ })
      (.Let [] (.LetPatDecl {
          pat := .Ident "capped_payload_length"
          type_ := none
          value := .FunApp (.DotProj (.Ident "Min") (.Ident "min")) ⟨
            .Term (.DotProj (.Ident "payload") (.Ident "length")),
            [.Term (.BinaryInfixFunApp
              (.Term (.DotProj (.Ident "orig") (.Ident "length")))
              (.Ident "-")
              (.Term (.Ident "capped_insertion_index")))]⟩ })
        (.BinaryInfixFunApp
          (.Term (.BinaryInfixFunApp
            (.Term (.FunApp (.DotProj (.Ident "orig") (.Ident "take"))
              ⟨.Term (.Ident "capped_insertion_index"), []⟩))
            (.Ident "++")
            (.Term (.FunApp (.DotProj (.Ident "payload") (.Ident "take"))
              ⟨.Term (.Ident "capped_payload_length"), []⟩))))
          (.Ident "++")
          (.Term (.FunApp (.DotProj (.Ident "orig") (.Ident "drop")) ⟨
            .Term (.BinaryInfixFunApp
              (.Term (.Ident "capped_insertion_index")) (.Ident "+") (.Term (.Ident "capped_payload_length"))),
            []⟩))))))

/-! ## Sanity lemmas (no OCaml counterpart) -/

theorem simple_lambda_eq (p : Ident) (b : Term) : simple_lambda p b = .Lambda ⟨.Ident_FB p, []⟩ b := rfl

/-- The four prologue commands are plain definitions without modifiers. -/
theorem prologue_defs_have_empty_modifier :
    (match rat_to_nat, list_ap, option_ap, splice with
     | .Def (.DefAsgn m1 _ _ _), .Def (.DefAsgn m2 _ _ _), .Def (.DefAsgn m3 _ _ _), .Def (.DefAsgn m4 _ _ _) =>
         m1 = empty_modifier ∧ m2 = empty_modifier ∧ m3 = empty_modifier ∧ m4 = empty_modifier
     | _, _, _, _ => False) := by
  simp [rat_to_nat, list_ap, option_ap, splice]

end SpecTec.Backend.Lean.Lean_builder
