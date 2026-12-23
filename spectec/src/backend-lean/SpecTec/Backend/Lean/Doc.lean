/-
The documents that `Render.lean` builds and their rendering to text: the subset of the OCaml `pprint` library
(version 20230830: `PPrintEngine.ml`, `PPrint.ml`) that the OCaml `render.ml` (at commit 2de84414c, see `Backend.lean`) uses, plus the
post-processing at the end of `render.ml` (`strip_trailing_whitespace_per_line`, `normalize_trailing_newline`). There
is no single OCaml counterpart file: the library is third-party (`open PPrint` in render.ml).

Combinators ported (same names, `open SpecTec.Backend.Lean.Doc` gives the OCaml `open PPrint` experience):
  `string`, `empty`, `space`, `hardline`, `^^`, `nest`, `group`, `separate`, and `ToBuffer.pretty 1.0 80 buf` as `pretty`.
Nothing else of PPrint is ported: render.ml uses no `break`/`ifflat`/`softline`/`align`/`flow`/....

Why a 7-constructor document and a 15-line renderer are faithful (proof sketch, NOT mechanised):
render.ml never builds an `IfFlat` node, the only place where the flatten flag (hence the page width 80 and the ribbon
1.0) influences the output. A `Group` whose requirement is infinite (it contains a `HardLine`) is dissolved by PPrint's
smart constructor `group`, so the assertion `not flatten` at a `HardLine` cannot fire. The output is therefore the pure
function `renderAux` below (indentation = sum of the enclosing `nest` amounts; `Group` is transparent). PPrint's
`ToBuffer` wrapper withholds `Blank`s and indentation until the next non-newline character; the withheld characters are
always trailing whitespace of a line, which `strip_trailing_whitespace_per_line` removes anyway, so indentation is
emitted eagerly here.

Deviations:
* The constructors are `Empty | Text | Blank | HardLine | Cat | Nest | Group` (PPrint's `String` constructor is `Text`,
  to keep clear of `String`; `Char`, `IfFlat`, ... do not exist). `Cat`/`Nest`/`Group` carry no cached `requirement`.
* `group x` is `Empty` for `Empty` and `Group x` otherwise; PPrint additionally returns `x` itself when `x` contains a
  `HardLine` (infinite requirement). The two documents render identically (`renderAux` ignores `Group`).
* `renderAux` threads an accumulator (like PPrint's buffer) so that rendering is linear in the output size.
* `String` payloads are NOT checked to be free of `'\n'` (PPrint assumes it, as does this port: such a newline would be
  emitted verbatim, without indentation).
* `strip_trailing_whitespace_per_line` / `normalize_trailing_newline` work on code points, OCaml on bytes: identical on
  valid UTF-8 because the characters tested (' ', '\t', '\n') are ASCII.
-/
import SpecTec.Backend.Lean.Util

namespace SpecTec.Backend.Lean.Doc
open SpecTec.Util

/-- PPrint's `document`. -/
inductive Document where
  | Empty
  | Text (s : String)
  | Blank (n : Nat)
  | HardLine
  | Cat (a b : Document)
  | Nest (n : Nat) (d : Document)
  | Group (d : Document)

/-- `PPrint.empty`. -/
def empty : Document := .Empty

/-- `PPrint.string s` (`""` is `Empty`). -/
def string (s : String) : Document := if s = "" then .Empty else .Text s

/-- `PPrint.space` (`Blank 1`). -/
def space : Document := .Blank 1

/-- `PPrint.hardline`. -/
def hardline : Document := .HardLine

/-- `PPrint.(^^)`: `Empty` is neutral on both sides (PPrintEngine.ml:496-503). OCaml's `^^` is right associative. -/
def cat (x y : Document) : Document :=
  match x, y with
  | .Empty, _ => y
  | _, .Empty => x
  | _, _ => .Cat x y

/-- NOTE: core Lean already has `^^` (Bool `xor`, `infixl:33`); both parses are tried and the one that type-checks
is used, so `string "a" ^^ hardline` works, but `a ^^ b = c` is parsed as `a ^^ (b = c)`: parenthesise `(a ^^ b) = c`. -/
infixr:67 " ^^ " => cat

/-- `PPrint.nest i x` (`Empty` stays `Empty`; OCaml asserts `i >= 0`, here `i : Nat`). -/
def nest (i : Nat) (x : Document) : Document :=
  match x with
  | .Empty => .Empty
  | _ => .Nest i x

/-- `PPrint.group x`, see the header (PPrint also dissolves a group with infinite requirement). -/
def group (x : Document) : Document :=
  match x with
  | .Empty => .Empty
  | _ => .Group x

/-- `PPrint.separate sep docs` (PPrint.ml:113-119): `foldli (fun i accu doc -> if i = 0 then doc else accu ^^ sep ^^ doc) empty docs`. -/
def separate (sep : Document) (docs : List Document) : Document :=
  (docs.foldl (fun (p : Nat × Document) doc =>
      (p.1 + 1, if p.1 == 0 then doc else p.2 ^^ (sep ^^ doc))) (0, Document.Empty)).2

/-- The layout function: `renderAux d indent acc` appends the rendering of `d` at indentation
`indent` to `acc`. `Group` is transparent, `Nest j` adds `j` to the indentation, `HardLine` is `"\n"` followed by
`indent` blanks. -/
def renderAux : Document → Nat → String → String
  | .Empty,    _, acc => acc
  | .Text s,   _, acc => acc ++ s
  | .Blank n,  _, acc => acc.pushn ' ' n
  | .HardLine, i, acc => (acc.push '\n').pushn ' ' i
  | .Cat a b,  i, acc => renderAux b i (renderAux a i acc)
  | .Nest j d, i, acc => renderAux d (i + j) acc
  | .Group d,  i, acc => renderAux d i acc

/-- `render d i`: the rendering of `d` at indentation `i`, on its own. -/
def render (d : Document) (i : Nat := 0) : String := renderAux d i ""

/-- `PPrint.ToBuffer.pretty 1.0 80 buf doc; Buffer.contents buf` (the width and the ribbon do not matter, see the header). -/
def pretty (d : Document) : String := render d 0

/-! ## Post-processing (the end of `render.ml`) -/

/-- `strip_trailing_whitespace_per_line`: drop the maximal suffix of `' '` / `'\t'` of every line. -/
def strip_trailing_whitespace_per_line (s : String) : String :=
  String.intercalate "\n" ((OCaml.Str.split_on_char '\n' s).map (fun line =>
    -- `String.sub line 0 (last_non_blank (String.length line))`
    String.ofList ((line.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t')).reverse)))

/-- `normalize_trailing_newline`: any run of trailing `'\n'` becomes exactly one. -/
def normalize_trailing_newline (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (fun c => c == '\n')).reverse) ++ "\n"

/-- The body of `render_script_to_string` after the document has been built:
`pretty |> strip_trailing_whitespace_per_line |> normalize_trailing_newline`. -/
def finalize (d : Document) : String :=
  normalize_trailing_newline (strip_trailing_whitespace_per_line (pretty d))

end SpecTec.Backend.Lean.Doc
