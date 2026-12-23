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

/-- OCaml: the local operator `(++)` on `atom list list`: glue the last group of the first to the first group of the
second. (OCaml fails on empty lists; `flatten` never produces them, see `flatten_ne_nil`.) -/
def cat (atomss1 atomss2 : List (List Atom)) : List (List Atom) :=
  match atomss1.reverse, atomss2 with
  | [], _ => atomss2
  | _, [] => atomss1
  | atoms1 :: atomss1r, atoms2 :: atomss2' => atomss1r.reverse ++ [atoms1 ++ atoms2] ++ atomss2'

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

end SpecTec.Xl.Mixop
