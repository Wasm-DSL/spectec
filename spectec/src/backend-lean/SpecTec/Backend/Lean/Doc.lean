/-
The subset of the `pprint` library (version 20230830: `PPrintEngine.ml`, `PPrint.ml`) that `backend-lean/render.ml` uses,
plus the post-processing of `render.ml:675-711` (`strip_trailing_whitespace_per_line`, `normalize_trailing_newline`).
There is no single OCaml counterpart file: the library is third-party (`open PPrint` in render.ml).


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
  `HardLine` (infinite requirement). The two documents render identically (`pretty_group`).
* `renderAux` threads an accumulator (like PPrint's buffer) so that rendering is linear in the output size.
* `String` payloads are NOT checked to be free of `'\n'` (PPrint assumes it, as does this port: such a newline would be
  emitted verbatim, without indentation).
* `strip_trailing_whitespace_per_line` / `normalize_trailing_newline` work on code points, OCaml on bytes: identical on
  valid UTF-8 because the characters tested (' ', '\t', '\n') are ASCII.
-/
import SpecTec.Util.OCaml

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
  deriving BEq, DecidableEq, Repr, Inhabited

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

/-! ## Post-processing of `render.ml:675-711` -/

/-- `strip_trailing_whitespace_per_line` (render.ml:681-692): drop the maximal suffix of `' '` / `'\t'` of every line. -/
def strip_trailing_whitespace_per_line (s : String) : String :=
  OCaml.Str.concat "\n" ((OCaml.Str.split_on_char '\n' s).map (fun line =>
    -- `String.sub line 0 (last_non_blank (String.length line))`
    String.ofList ((line.toList.reverse.dropWhile (fun c => c == ' ' || c == '\t')).reverse)))

/-- `normalize_trailing_newline` (render.ml:697-704): any run of trailing `'\n'` becomes exactly one. -/
def normalize_trailing_newline (s : String) : String :=
  String.ofList ((s.toList.reverse.dropWhile (fun c => c == '\n')).reverse) ++ "\n"

/-- The body of `render_script_to_string` (render.ml:706-711) after the document has been built:
`pretty |> strip_trailing_whitespace_per_line |> normalize_trailing_newline`. -/
def finalize (d : Document) : String :=
  normalize_trailing_newline (strip_trailing_whitespace_per_line (pretty d))

/-! ## Sanity lemmas (no OCaml counterpart) -/

theorem pushn_append (s : String) (c : Char) (n : Nat) : s.pushn c n = s ++ "".pushn c n := by
  induction n with
  | zero => simp [String.pushn_eq_repeat_push, Nat.repeat]
  | succ n ih =>
    simp only [String.pushn_eq_repeat_push, Nat.repeat] at ih ⊢
    rw [ih, String.push_eq_append, String.push_eq_append, String.append_assoc]

/-- The accumulator is only appended to. -/
theorem renderAux_acc (d : Document) (i : Nat) (acc : String) :
    renderAux d i acc = acc ++ renderAux d i "" := by
  induction d generalizing i acc with
  | Empty => simp [renderAux]
  | Text s => simp [renderAux]
  | Blank n => simp only [renderAux]; exact pushn_append acc ' ' n
  | HardLine =>
    simp only [renderAux]
    rw [pushn_append (acc.push '\n') ' ' i, pushn_append ("".push '\n') ' ' i]
    simp [String.push_eq_append, String.append_assoc]
  | Cat a b iha ihb =>
    simp only [renderAux]
    rw [ihb i (renderAux a i acc), iha i acc, ihb i (renderAux a i ""), iha i "", String.append_assoc]
  | Nest j d ih => simp only [renderAux]; exact ih _ _
  | Group d ih => simp only [renderAux]; exact ih _ _


theorem render_empty (i : Nat) : render .Empty i = "" := rfl
theorem render_text (s : String) (i : Nat) : render (.Text s) i = s := by simp [render, renderAux]
theorem render_cat_con (a b : Document) (i : Nat) : render (.Cat a b) i = render a i ++ render b i := by
  simp only [render, renderAux]
  rw [renderAux_acc b i (renderAux a i "")]
theorem render_nest_con (j : Nat) (d : Document) (i : Nat) : render (.Nest j d) i = render d (i + j) := rfl
theorem render_group_con (d : Document) (i : Nat) : render (.Group d) i = render d i := rfl

/-- `string` renders its argument (also for `""`, which becomes `Empty`). -/
theorem render_string (s : String) (i : Nat) : render (string s) i = s := by
  unfold string
  split
  · rename_i h; subst h; rfl
  · exact render_text s i

/-- The smart constructor `^^` renders as the concatenation of the renderings (any indentation). -/
theorem render_cat (a b : Document) (i : Nat) : render (a ^^ b) i = render a i ++ render b i := by
  cases a <;> cases b <;> simp [cat, render_cat_con, render_empty]

/-- Document algebra: `^^` is associative on rendered output. -/
theorem render_cat_assoc (a b c : Document) (i : Nat) :
    render ((a ^^ b) ^^ c) i = render (a ^^ (b ^^ c)) i := by
  simp only [render_cat, String.append_assoc]

/-- `empty` is a left unit (also as a document, not only on rendered output). -/
theorem cat_empty_left (x : Document) : (empty ^^ x) = x := by
  cases x <;> rfl

/-- `empty` is a right unit. -/
theorem cat_empty_right (x : Document) : (x ^^ empty) = x := by
  cases x <;> rfl

/-- `nest` adds up. -/
theorem render_nest_nest (i j : Nat) (d : Document) (k : Nat) :
    render (nest i (nest j d)) k = render (nest (i + j) d) k := by
  cases d <;> simp [nest, render_nest_con, Nat.add_assoc]

theorem render_nest (j : Nat) (d : Document) (i : Nat) : render (nest j d) i = render d (i + j) := by
  cases d <;> simp [nest, render_nest_con, render_empty]

/-- `group` does not change the layout (`render (group d) = render d`). -/
theorem render_group (d : Document) (i : Nat) : render (group d) i = render d i := by
  cases d <;> simp [group, render_group_con, render_empty]

/-- Does the document contain a `HardLine`? -/
def has_hardline : Document → Bool
  | .Empty => false
  | .Text _ => false
  | .Blank _ => false
  | .HardLine => true
  | .Cat a b => has_hardline a || has_hardline b
  | .Nest _ d => has_hardline d
  | .Group d => has_hardline d

theorem renderAux_indent_irrel (d : Document) (h : has_hardline d = false) (i i' : Nat) (acc : String) :
    renderAux d i acc = renderAux d i' acc := by
  induction d generalizing i i' acc with
  | Empty => rfl
  | Text s => rfl
  | Blank n => rfl
  | HardLine => simp [has_hardline] at h
  | Cat a b iha ihb =>
    simp only [has_hardline, Bool.or_eq_false_iff] at h
    simp only [renderAux]
    rw [iha h.1 i i' acc, ihb h.2 i i']
  | Nest j d ih => simp only [has_hardline] at h; simp only [renderAux]; exact ih h _ _ _
  | Group d ih => simp only [has_hardline] at h; simp only [renderAux]; exact ih h _ _ _

/-- Without a `hardline`, the indentation is invisible. -/
theorem render_nest_of_no_hardline (j : Nat) (d : Document) (h : has_hardline d = false) (i : Nat) :
    render (nest j d) i = render d i := by
  rw [render_nest]
  exact renderAux_indent_irrel d h _ _ _

theorem render_hardline (i : Nat) : render hardline i = "\n" ++ "".pushn ' ' i := by
  simp only [hardline, render, renderAux]
  rw [pushn_append]
  rfl

/-- `separate`: the empty list. -/
theorem separate_nil (sep : Document) : separate sep [] = .Empty := rfl

/-- `separate`: a singleton is the element itself. -/
theorem separate_singleton (sep d : Document) : separate sep [d] = d := rfl

theorem separate_fold (sep : Document) (i : Nat) (ds : List Document) (n : Nat) (acc : Document) :
    render (ds.foldl (fun (p : Nat × Document) doc =>
        (p.1 + 1, if p.1 == 0 then doc else p.2 ^^ (sep ^^ doc))) (n + 1, acc)).2 i =
      render acc i ++ String.join (ds.map (fun d => render sep i ++ render d i)) := by
  induction ds generalizing n acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons]
    have : (n + 1 == 0) = false := by simp
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    rw [ih (n + 1)]
    simp [render_cat, String.append_assoc]

/-- `separate sep (x :: xs)` renders as `x`, then `sep` and the next element, for every remaining element. -/
theorem render_separate_cons (sep x : Document) (xs : List Document) (i : Nat) :
    render (separate sep (x :: xs)) i = render x i ++ String.join (xs.map (fun d => render sep i ++ render d i)) := by
  unfold separate
  simp only [List.foldl_cons]
  have : ((0 : Nat) == 0) = true := by rfl
  simp only [this, ↓reduceIte, Nat.zero_add]
  exact separate_fold sep i xs 0 x

/-! ### `finalize` -/

/-- The characters removed by `strip_trailing_whitespace_per_line`. -/
def is_blank (c : Char) : Bool := c == ' ' || c == '\t'

/-- Stripping the trailing blanks of one line (as a list of characters). -/
def strip_line (l : List Char) : List Char := (l.reverse.dropWhile is_blank).reverse

theorem dropWhile_idem {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p).dropWhile p = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = true
    · simp [List.dropWhile, h, ih]
    · simp at h; simp [List.dropWhile, h]

/-- Stripping is idempotent. -/
theorem strip_line_idem (l : List Char) : strip_line (strip_line l) = strip_line l := by
  unfold strip_line
  simp only [List.reverse_reverse, dropWhile_idem]

/-- The stripped line does not end in a blank. -/
theorem strip_line_last (l : List Char) (c : Char) (h : (strip_line l).getLast? = some c) : is_blank c = false := by
  unfold strip_line at h
  rw [List.getLast?_reverse] at h
  cases hl : l.reverse.dropWhile is_blank with
  | nil => simp [hl] at h
  | cons x xs =>
    rw [hl] at h
    simp at h
    subst h
    have := List.head_dropWhile_not (p := is_blank) (l := l.reverse)
    simp [hl] at this
    simpa using this

/-- `normalize_trailing_newline s` ends in `'\n'`, and in exactly one. -/
theorem normalize_trailing_newline_toList (s : String) :
    (normalize_trailing_newline s).toList = (s.toList.reverse.dropWhile (fun c => c == '\n')).reverse ++ ['\n'] := by
  simp [normalize_trailing_newline, String.toList_append, String.toList_ofList]

/-- Idempotence of `normalize_trailing_newline` (the result already ends in exactly one `'\n'`). -/
theorem normalize_trailing_newline_idem (s : String) :
    normalize_trailing_newline (normalize_trailing_newline s) = normalize_trailing_newline s := by
  unfold normalize_trailing_newline
  simp [String.toList_append, String.toList_ofList, List.reverse_append, dropWhile_idem]

theorem normalize_trailing_newline_getLast (s : String) :
    (normalize_trailing_newline s).toList.getLast? = some '\n' := by
  rw [normalize_trailing_newline_toList]
  simp

/-- The output of `finalize` always ends in a newline. -/
theorem finalize_getLast (d : Document) : (finalize d).toList.getLast? = some '\n' :=
  normalize_trailing_newline_getLast _

/-- `finalize` is stable under a second `normalize_trailing_newline`. -/
theorem finalize_idem_normalize (d : Document) :
    normalize_trailing_newline (finalize d) = finalize d :=
  normalize_trailing_newline_idem _

/-- The empty document finalizes to a single newline. -/
theorem finalize_empty : finalize .Empty = "\n" := by decide

end SpecTec.Backend.Lean.Doc
