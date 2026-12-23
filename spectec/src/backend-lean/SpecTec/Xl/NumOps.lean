/-
Port of `to_string` of `spectec/src/xl/num.ml`, the only operation of num.ml that the Lean backend needs (`Il.Print`
prints `NumE` with it, in failure messages). The types are in `Xl/Num.lean`. The arithmetic of num.ml (`cvt`,
`narrow`, `widen`, `abs`, `un`, `bin`, `bin_partial`, `cmp`, ...) is not ported: the Lean backend never evaluates IL
expressions.
-/
import SpecTec.Xl.Num
import SpecTec.Util.OCamlFloat

namespace SpecTec.Xl.Num
open SpecTec.Util.OCamlFloat (format_g)

/-! ## Printing -/

/-- `Nat n -> "n"`, `Int i -> "+i"` / `"-i"` (zero prints `+0`), `Rat q -> "num/den"` (always, also `3/1`, `1/0`),
`Real r -> "%.17g"`. Zarith's `Z.to_string` is `toString` on `Int`, `Z.zero` is `0`, `Z.abs i` is `(i.natAbs : Int)`. -/
def to_string : Num → String
  | .Nat n => toString (n : Int)
  | .Int i => (if i ≥ 0 then "+" else "-") ++ toString (i.natAbs : Int)
  | .Rat q => toString (Q.num q) ++ "/" ++ toString (Q.den q : Int)
  | .Real r => format_g 17 r

end SpecTec.Xl.Num
