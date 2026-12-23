/-
Port of `to_string` of `spectec/src/xl/num.ml`, the only operation of num.ml that the Lean backend needs (`Il.Print`
prints `NumE` with it, in failure messages). The types are in `Xl/Num.lean`. The arithmetic of num.ml (`cvt`,
`narrow`, `widen`, `abs`, `un`, `bin`, `bin_partial`, `cmp`, ...) is not ported: the Lean backend never evaluates IL
expressions.
-/
import SpecTec.Util.Zarith

namespace SpecTec.Xl.Num
open SpecTec.Util.Zarith

/-! ## Printing -/

/-- `Nat n -> "n"`, `Int i -> "+i"` / `"-i"` (zero prints `+0`), `Rat q -> "num/den"` (always, also `3/1`, `1/0`),
`Real r -> "%.17g"`. -/
def to_string : Num → String
  | .Nat n => Z.to_string n
  | .Int i => (if i ≥ Z.zero then "+" else "-") ++ Z.to_string (Z.abs i)
  | .Rat q => Z.to_string (Q.num q) ++ "/" ++ Z.to_string (Q.den q)
  | .Real r => format_g 17 r

/-! ## Sanity lemmas -/

theorem to_string_int (i : Int) :
    to_string (.Int i) = (if 0 ≤ i then "+" else "-") ++ toString (i.natAbs : Int) := rfl
theorem to_string_rat (q : Q) : to_string (.Rat q) = toString q.num ++ "/" ++ toString (q.den : Int) := rfl

end SpecTec.Xl.Num
