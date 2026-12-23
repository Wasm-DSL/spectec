/-
Port of `spectec/src/xl/mixop.ml`.
-/
import SpecTec.Util.Wf
import SpecTec.Xl.Atom

namespace SpecTec.Xl.Mixop
open SpecTec.Xl

abbrev Atom := SpecTec.Xl.Atom.Atom

/-- OCaml: `type 'a mixop`. -/
inductive Mixop (α : Type) where
  | Arg (x : α)
  | Atom (atom : Atom)
  | Brack (l : Atom) (mixop : Mixop α) (r : Atom)
  | Infix (mixop1 : Mixop α) (atom : Atom) (mixop2 : Mixop α)
  | Seq (mixops : List (Mixop α))
  deriving Repr, Inhabited

mutual
def beq_mixop [BEq α] (u v : Mixop α) : Bool :=
  match u with
  | .Arg x => (match v with | .Arg x' => x == x' | _ => false)
  | .Atom atom => (match v with | .Atom atom' => atom == atom' | _ => false)
  | .Brack l mixop r => (match v with | .Brack l' mixop' r' => l == l' && beq_mixop mixop mixop' && r == r' | _ => false)
  | .Infix mixop1 atom mixop2 => (match v with | .Infix mixop1' atom' mixop2' => beq_mixop mixop1 mixop1' && atom == atom' && beq_mixop mixop2 mixop2' | _ => false)
  | .Seq mixops => (match v with | .Seq mixops' => beq_mixops mixops mixops' | _ => false)
termination_by structural u
def beq_mixops [BEq α] (u v : List (Mixop α)) : Bool :=
  match u with
  | [] => (match v with | [] => true | _ => false)
  | x :: xs => (match v with | x' :: xs' => beq_mixop x x' && beq_mixops xs xs' | _ => false)
termination_by structural u
end

instance [BEq α] : BEq (Mixop α) := ⟨beq_mixop⟩

def map (f : α → β) : Mixop α → Mixop β
  | .Arg x => .Arg (f x)
  | .Atom at_ => .Atom at_
  | .Brack at1 mixop at2 => .Brack at1 (map f mixop) at2
  | .Infix mixop1 at_ mixop2 => .Infix (map f mixop1) at_ (map f mixop2)
  | .Seq mixops => .Seq (mixops.map (fun m => map f m))
termination_by m => sizeOf m

/-- Monadic `map`, visiting the arguments in OCaml's order (`Infix`: `mixop1` first; `Seq`: left to right). -/
def mapM {m : Type → Type} [Monad m] (f : α → m β) : Mixop α → m (Mixop β)
  | .Arg x => do pure (.Arg (← f x))
  | .Atom at_ => pure (.Atom at_)
  | .Brack at1 mixop at2 => do pure (.Brack at1 (← mapM f mixop) at2)
  | .Infix mixop1 at_ mixop2 => do
    let mixop1' ← mapM f mixop1
    let mixop2' ← mapM f mixop2
    pure (.Infix mixop1' at_ mixop2')
  | .Seq mixops => do pure (.Seq (← mixops.attach.mapM (fun ⟨m, _⟩ => mapM f m)))
termination_by m => sizeOf m

def fold (f : β → α → β) (x : β) : Mixop α → β
  | .Arg y => f x y
  | .Atom _ => x
  | .Brack _ mixop _ => fold f x mixop
  | .Infix mixop1 _ mixop2 => fold f (fold f x mixop1) mixop2
  | .Seq mixops => mixops.foldl (fun acc m => fold f acc m) x
termination_by m => sizeOf m

def map_atoms (f : Atom → Atom) : Mixop α → Mixop α
  | .Arg x => .Arg x
  | .Atom at_ => .Atom (f at_)
  | .Brack at1 mixop at2 => .Brack (f at1) (map_atoms f mixop) (f at2)
  | .Infix mixop1 at_ mixop2 => .Infix (map_atoms f mixop1) (f at_) (map_atoms f mixop2)
  | .Seq mixops => .Seq (mixops.map (fun m => map_atoms f m))
termination_by m => sizeOf m

/-- `map_atoms` with an effectful `f`, in OCaml's evaluation order (`Brack`: right atom, inner mixop, left atom;
`Infix`: `mixop2`, the atom, `mixop1`; `Seq` left to right). (no OCaml counterpart) -/
def map_atomsM {m : Type → Type} [Monad m] (f : Atom → m Atom) : Mixop α → m (Mixop α)
  | .Arg x => pure (.Arg x)
  | .Atom at_ => do pure (.Atom (← f at_))
  | .Brack at1 mixop at2 => do
    let at2' ← f at2
    let mixop' ← map_atomsM f mixop
    let at1' ← f at1
    pure (.Brack at1' mixop' at2')
  | .Infix mixop1 at_ mixop2 => do
    let mixop2' ← map_atomsM f mixop2
    let at' ← f at_
    let mixop1' ← map_atomsM f mixop1
    pure (.Infix mixop1' at' mixop2')
  | .Seq mixops => do
    let mixops' ← mixops.attach.mapM (fun ⟨x, _⟩ => map_atomsM f x)
    pure (.Seq mixops')
termination_by m => sizeOf m

/-- OCaml: `iter_atoms f mixop` (runs `f` on every atom for its side effect). Here: the atoms IN THE ORDER IN WHICH
OCAML CALLS `f`: `map_atoms` evaluates constructor arguments right to left, so `Brack` visits `r`, the inner mixop,
then `l`, and `Infix` visits `mixop2`, the atom, then `mixop1`; `Seq` is visited left to right (`List.map`). -/
def atoms : Mixop α → List Atom
  | .Arg _ => []
  | .Atom at_ => [at_]
  | .Brack at1 mixop at2 => at2 :: atoms mixop ++ [at1]
  | .Infix mixop1 at_ mixop2 => atoms mixop2 ++ at_ :: atoms mixop1
  | .Seq mixops => mixops.flatMap (fun m => atoms m)
termination_by m => sizeOf m

def arity (mixop : Mixop α) : Nat := fold (fun n _ => n + 1) 0 mixop

/-- Worker for `apply`: replaces the arguments left to right by the elements of `xs`, returning the unused rest;
`none` if `xs` is too short (OCaml: `List.hd` fails). -/
def applyAux : Mixop α → List β → Option (Mixop β × List β)
  | .Arg _, xs => match xs with
    | [] => none
    | x :: xs' => some (.Arg x, xs')
  | .Atom at_, xs => some (.Atom at_, xs)
  | .Brack at1 mixop at2, xs => do
    let (m', xs') ← applyAux mixop xs
    pure (.Brack at1 m' at2, xs')
  | .Infix mixop1 at_ mixop2, xs => do
    let (m1', xs1) ← applyAux mixop1 xs
    let (m2', xs2) ← applyAux mixop2 xs1
    pure (.Infix m1' at_ m2', xs2)
  | .Seq mixops, xs => do
    let (ms', xs') ← mixops.attach.foldlM (init := (([] : List (Mixop β)), xs)) (fun (acc, xs) ⟨m, _⟩ => do
      let (m', xs') ← applyAux m xs
      pure (m' :: acc, xs'))
    pure (.Seq ms'.reverse, xs')
termination_by m => sizeOf m

/-- OCaml: `apply mixop xs` (asserts that exactly all of `xs` is consumed). `none` models the failure cases: OCaml
raises `Failure "tl"` if `xs` is too short (`xs.length < arity`) and `Assert_failure` (mixop.ml:50) if too long;
callers must map `none` accordingly. -/
def apply (mixop : Mixop α) (xs : List β) : Option (Mixop β) :=
  match applyAux mixop xs with
  | some (m, []) => some m
  | _ => none

/-- OCaml: the local operator `(++)` on `atom list list`: glue the last group of the first to the first group of the
second. (OCaml fails on empty lists; `flatten` never produces them, see `flatten_ne_nil`.) -/
def cat (atomss1 atomss2 : List (List Atom)) : List (List Atom) :=
  match atomss1.reverse, atomss2 with
  | [], _ => atomss2
  | _, [] => atomss1
  | atoms1 :: atomss1r, atoms2 :: atomss2' => atomss1r.reverse ++ [atoms1 ++ atoms2] ++ atomss2'

def head : Mixop α → Option Atom
  | .Arg _ => none
  | .Atom atom | .Brack atom _ _ | .Infix _ atom _ => some atom
  | .Seq mixops => mixops.attach.findSome? (fun ⟨m, _⟩ => head m)
termination_by m => sizeOf m

def flatten : Mixop α → List (List Atom)
  | .Arg _ => [[], []]
  | .Atom atom => [[atom]]
  | .Brack l mixop r => cat (cat [[l]] (flatten mixop)) [[r]]
  | .Infix mixop1 atom mixop2 => cat (cat (flatten mixop1) [[atom]]) (flatten mixop2)
  | .Seq mixops => (mixops.map (fun m => flatten m)).foldl cat [[]]
termination_by m => sizeOf m

/-- OCaml: `List.compare cmp`: lexicographic, a proper prefix is smaller. -/
def list_compare (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmp a b with
    | .eq => list_compare cmp as bs
    | o => o

def compare (mixop1 : Mixop α) (mixop2 : Mixop β) : Ordering :=
  list_compare (list_compare Atom.compare) (flatten mixop1) (flatten mixop2)

def eq (mixop1 : Mixop α) (mixop2 : Mixop β) : Bool :=
  compare mixop1 mixop2 == .eq

def to_string_with (f : α → String) (s : String) : Mixop α → String
  | .Arg x => f x
  | .Seq mixops => s.intercalate (mixops.map (fun m => to_string_with f s m))
  | .Atom atom => Atom.to_string atom
  | .Brack l mixop r => Atom.to_string l ++ to_string_with f s mixop ++ Atom.to_string r
  | .Infix mixop1 atom mixop2 => to_string_with f s mixop1 ++ Atom.to_string atom ++ to_string_with f s mixop2
termination_by m => sizeOf m

def is_arg : Mixop α → Bool
  | .Arg _ => true
  | _ => false

def to_string (mixop : Mixop α) : String :=
  match mixop with
  | .Seq (.Atom a :: tail) => if tail.all is_arg then Atom.to_string a else to_string_with (fun _ => "%") "" mixop
  | mixop => to_string_with (fun _ => "%") "" mixop

/-! ## Sanity lemmas -/

theorem list_compare_refl {cmp : α → α → Ordering} (h : ∀ a, cmp a a = .eq) (l : List α) :
    list_compare cmp l l = .eq := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [list_compare, h, ih]

/-- `cat` never produces the empty list from non-empty lists. -/
theorem cat_ne_nil {a b : List (List Atom)} (ha : a ≠ []) (hb : b ≠ []) : cat a b ≠ [] := by
  unfold cat
  cases hr : a.reverse with
  | nil => simp_all
  | cons x xs =>
    cases b with
    | nil => simp_all
    | cons y ys => simp

/-- `eq` is reflexive (it compares flattened atom sequences, ignoring the arguments). -/
theorem eq_refl (m : Mixop α) : eq m m = true := by
  have h : ∀ l : List Atom, list_compare Atom.compare l l = .eq :=
    list_compare_refl (fun a => Atom.compare'_refl a.it)
  simp [eq, compare, list_compare_refl h]

end SpecTec.Xl.Mixop
