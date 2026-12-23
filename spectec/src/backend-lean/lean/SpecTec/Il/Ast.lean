/-
Port of `spectec/src/il/ast.ml` (the internal language: output of elaboration, input and output of every middle-end
pass, input of the backends).

Conventions: OCaml type `foo` becomes `Foo`, constructors keep their OCaml names.
* A phrase type that takes part in recursion (`typ`, `exp`, `path`, `sym`, `arg`, `param`, `prem`, `def`) is a
  single-constructor inductive `Foo.mk (it : Foo') (at_ : Region) [(note : Typ)]` with accessors `.it`, `.at_`, `.note`.
  Anonymous-constructor syntax `⟨it, at_⟩` / `⟨it, at_, note⟩` builds and matches them.
* Non-recursive phrase types (`deftyp`, `inst`, `rule`, `clause`, `prod`, `hintdef`) are `Phrase Foo'`.
* Tuple types stay tuples, so OCaml patterns carry over literally: `(atom, (t, qs, prems), hints)`.
* Lean checks the mutual blocks in dependency order; the declarations below are split into the strongly connected
  components of the OCaml `type ... and ...` chain (smaller blocks elaborate much faster and give smaller induction
  principles).
-/
import SpecTec.Util.Source
import SpecTec.Xl.Atom
import SpecTec.Xl.Bool
import SpecTec.Xl.Num
import SpecTec.Xl.Mixop

namespace SpecTec.Il.Ast
open SpecTec.Util.Source
open SpecTec.Xl

/-! ## Terminals -/

abbrev Num := Num.Num
abbrev Text := String
/-- OCaml: `type id = string phrase` (called `Ident` because `Id` is Lean's identity monad). -/
abbrev Ident := Phrase String
abbrev Atom := Atom.Atom
/-- OCaml: `type mixop = unit Mixop.mixop`. -/
abbrev Mixop := Mixop.Mixop Unit

abbrev Numtyp := Num.Typ
/-- OCaml: `optyp = [Bool.typ | Num.typ]`. -/
inductive Optyp | bool (t : Bool.Typ) | num (t : Num.Typ)
  deriving DecidableEq, Repr, Hashable, Inhabited
/-- OCaml: `unop = [Bool.unop | Num.unop]`. -/
inductive Unop | bool (op : Bool.Unop) | num (op : Num.Unop)
  deriving DecidableEq, Repr, Hashable, Inhabited
/-- OCaml: `binop = [Bool.binop | Num.binop]`. -/
inductive Binop | bool (op : Bool.Binop) | num (op : Num.Binop)
  deriving DecidableEq, Repr, Hashable, Inhabited
/-- OCaml: `cmpop = [Bool.cmpop | Num.cmpop]`. -/
inductive Cmpop | bool (op : Bool.Cmpop) | num (op : Num.Cmpop)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- OCaml: `check = Unchecked | Checked` (the flag on `CaseE` and `StrE`). -/
inductive Check | Unchecked | Checked
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The expression of a hint: an EL expression in the OCaml; here only `BoolE b` is kept (`Other` holds the text
`El.Print.string_of_exp` gives for any other expression), because the Lean backend only ever asks whether a hint
expression is `BoolE true` (deviation from the OCaml type: there is no EL AST in this project). -/
inductive HintExp where
  | BoolE (b : Bool)
  | Other (s : String)
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- OCaml: `hint = {hintid : id; hintexp : El.Ast.exp}` (`hintexp` reduced to `HintExp`, see above). -/
structure Hint where
  hintid : Ident
  hintexp : HintExp
  deriving Repr, Inhabited

/-! ## Iteration, types, expressions, paths, grammar symbols, arguments (one recursive knot) -/

mutual

inductive Iter where
  | Opt                                        -- `?`
  | List                                       -- `*`
  | List1                                      -- `+`
  | ListN (e : Exp) (id : Option Ident)        -- `^` exp

inductive Typ where
  | mk (it : Typ') (at_ : Region)

inductive Typ' where
  | VarT (id : Ident) (args : List Arg)        -- typid( arg* )
  | BoolT                                      -- `bool`
  | NumT (t : Numtyp)                          -- numtyp
  | TextT                                      -- `text`
  | TupT (ets : List (Ident × Typ))            -- (id : typ, ..., id : typ)
  | IterT (t : Typ) (iter : Iter)              -- typ iter

inductive Exp where
  | mk (it : Exp') (at_ : Region) (note : Typ)

inductive Exp' where
  | VarE (id : Ident)                                          -- varid
  | BoolE (b : Bool)                                           -- bool
  | NumE (n : Num)                                             -- num
  | TextE (t : Text)                                           -- text
  | UnE (op : Unop) (t : Optyp) (e : Exp)                      -- unop exp
  | BinE (op : Binop) (t : Optyp) (e1 e2 : Exp)                -- exp binop exp
  | CmpE (op : Cmpop) (t : Optyp) (e1 e2 : Exp)                -- exp cmpop exp
  | TupE (es : List Exp)                                       -- ( exp* )
  | ProjE (e : Exp) (i : Nat)                                  -- exp.i
  | CaseE (op : Mixop) (e : Exp) (c : Check)                   -- atom exp?
  | UncaseE (e : Exp) (op : Mixop)                             -- exp!mixop
  | OptE (eo : Option Exp)                                     -- exp?
  | TheE (e : Exp)                                             -- exp!
  | StrE (efs : List (Atom × Exp)) (c : Check)                 -- { expfield* }
  | DotE (e : Exp) (atom : Atom)                               -- exp.atom
  | CompE (e1 e2 : Exp)                                        -- exp @ exp
  | ListE (es : List Exp)                                      -- [exp ... exp]
  | LiftE (e : Exp)                                            -- exp : _? <: _*
  | MemE (e1 e2 : Exp)                                         -- exp `<-` exp
  | LenE (e : Exp)                                             -- |exp|
  | CatE (e1 e2 : Exp)                                         -- exp :: exp
  | IdxE (e1 e2 : Exp)                                         -- exp[exp]
  | SliceE (e1 e2 e3 : Exp)                                    -- exp[exp : exp]
  | UpdE (e1 : Exp) (p : Path) (e2 : Exp)                      -- exp[path = exp]
  | ExtE (e1 : Exp) (p : Path) (e2 : Exp)                      -- exp[path =.. exp]
  | IfE (e1 e2 e3 : Exp)                                       -- `if` exp exp exp
  | CallE (id : Ident) (args : List Arg)                       -- defid( arg* )
  | IterE (e : Exp) (iterexp : Iter × List (Ident × Exp))      -- exp iter
  | CvtE (e : Exp) (t1 t2 : Numtyp)                            -- exp : typ1 <:> typ2
  | SubE (e : Exp) (t1 t2 : Typ)                               -- exp : typ1 <: typ2

inductive Path where
  | mk (it : Path') (at_ : Region) (note : Typ)

inductive Path' where
  | RootP
  | IdxP (p : Path) (e : Exp)                                  -- path[exp]
  | SliceP (p : Path) (e1 e2 : Exp)                            -- path[exp : exp]
  | DotP (p : Path) (atom : Atom)                              -- path.atom

inductive Sym where
  | mk (it : Sym') (at_ : Region)

inductive Sym' where
  | VarG (id : Ident) (args : List Arg)                        -- gramid( arg* )
  | NumG (n : Int)                                             -- num
  | TextG (s : String)                                         -- text
  | EpsG                                                       -- epsilon
  | SeqG (gs : List Sym)                                       -- sym sym
  | AltG (gs : List Sym)                                       -- sym | sym
  | RangeG (g1 g2 : Sym)                                       -- sym | ... | sym
  | IterG (g : Sym) (iterexp : Iter × List (Ident × Exp))      -- sym iter
  | AttrG (e : Exp) (g : Sym)                                  -- exp : sym

inductive Arg where
  | mk (it : Arg') (at_ : Region)

inductive Arg' where
  | ExpA (e : Exp)                                             -- exp
  | TypA (t : Typ)                                             -- `syntax` typ
  | DefA (id : Ident)                                          -- `def` defid
  | GramA (g : Sym)                                            -- `grammar` sym

end

/-- OCaml: `expfield = atom * exp`. -/
abbrev Expfield := Atom × Exp
/-- OCaml: `iterexp = iter * (id * exp) list`. -/
abbrev Iterexp := Iter × List (Ident × Exp)

/-! ## Parameters / quantifiers -/

mutual
inductive Param where
  | mk (it : Param') (at_ : Region)

inductive Param' where
  | ExpP (id : Ident) (t : Typ)                                -- varid : typ
  | TypP (id : Ident)                                          -- `syntax` varid
  | DefP (id : Ident) (ps : List Param) (t : Typ)              -- `def` defid params : typ
  | GramP (id : Ident) (ps : List Param) (t : Typ)             -- `grammar` gramid param : typ
end

/-- OCaml: `quant = param`. -/
abbrev Quant := Param

/-! ## Premises -/

mutual
inductive Prem where
  | mk (it : Prem') (at_ : Region)

inductive Prem' where
  | RulePr (id : Ident) (args : List Arg) (op : Mixop) (e : Exp)   -- premise
  | IfPr (e : Exp)                                                 -- side condition
  | LetPr (qs : List Quant) (e1 e2 : Exp)                          -- binding
  | ElsePr                                                         -- otherwise
  | IterPr (pr : Prem) (iterexp : Iterexp)                         -- iteration
  | NegPr (pr : Prem)                                              -- negated premise
end

/-! ## Type definitions -/

/-- OCaml: `typfield = atom * (typ * quant list * prem list) * hint list` (record field). -/
abbrev Typfield := Atom × (Typ × List Quant × List Prem) × List Hint
/-- OCaml: `typcase = mixop * (typ * quant list * prem list) * hint list` (variant case). -/
abbrev Typcase := Mixop × (Typ × List Quant × List Prem) × List Hint

inductive Deftyp' where
  | AliasT (t : Typ)                           -- type alias
  | StructT (tfs : List Typfield)              -- record type
  | VariantT (tcs : List Typcase)              -- variant type

abbrev Deftyp := Phrase Deftyp'

/-! ## Definitions -/

inductive Inst' where
  | InstD (qs : List Quant) (args : List Arg) (dt : Deftyp)        -- family instance clause
abbrev Inst := Phrase Inst'

inductive Rule' where
  | RuleD (id : Ident) (qs : List Quant) (op : Mixop) (e : Exp) (prems : List Prem)   -- relation rule
abbrev Rule := Phrase Rule'

inductive Clause' where
  | DefD (qs : List Quant) (args : List Arg) (e : Exp) (prems : List Prem)            -- definition clause
abbrev Clause := Phrase Clause'

inductive Prod' where
  | ProdD (qs : List Quant) (g : Sym) (e : Exp) (prems : List Prem)                   -- grammar production
abbrev Prod := Phrase Prod'

inductive Hintdef' where
  | TypH (id : Ident) (hints : List Hint)
  | RelH (id : Ident) (hints : List Hint)
  | DecH (id : Ident) (hints : List Hint)
  | GramH (id : Ident) (hints : List Hint)
  | RuleH (id1 id2 : Ident) (hints : List Hint)
abbrev Hintdef := Phrase Hintdef'

mutual
inductive Def where
  | mk (it : Def') (at_ : Region)

inductive Def' where
  | TypD (id : Ident) (ps : List Param) (insts : List Inst)                           -- syntax type (family)
  | RelD (id : Ident) (ps : List Param) (op : Mixop) (t : Typ) (rules : List Rule)    -- relation
  | DecD (id : Ident) (ps : List Param) (t : Typ) (clauses : List Clause)             -- definition
  | GramD (id : Ident) (ps : List Param) (t : Typ) (prods : List Prod)                -- grammar
  | RecD (ds : List Def)                                                              -- recursive
  | HintD (hd : Hintdef)
end

/-! ## Scripts -/

abbrev Script := List Def

/-! ## Accessors for the phrase-like inductives (OCaml: `x.it`, `x.at`, `x.note`) -/

def Typ.it : Typ → Typ' | .mk it _ => it
def Typ.at_ : Typ → Region | .mk _ at_ => at_
def Exp.it : Exp → Exp' | .mk it _ _ => it
def Exp.at_ : Exp → Region | .mk _ at_ _ => at_
def Exp.note : Exp → Typ | .mk _ _ note => note
def Path.it : Path → Path' | .mk it _ _ => it
def Path.at_ : Path → Region | .mk _ at_ _ => at_
def Path.note : Path → Typ | .mk _ _ note => note
def Sym.it : Sym → Sym' | .mk it _ => it
def Sym.at_ : Sym → Region | .mk _ at_ => at_
def Arg.it : Arg → Arg' | .mk it _ => it
def Arg.at_ : Arg → Region | .mk _ at_ => at_
def Param.it : Param → Param' | .mk it _ => it
def Param.at_ : Param → Region | .mk _ at_ => at_
def Prem.it : Prem → Prem' | .mk it _ => it
def Prem.at_ : Prem → Region | .mk _ at_ => at_
def Def.it : Def → Def' | .mk it _ => it
def Def.at_ : Def → Region | .mk _ at_ => at_

/-! ## Structural equality (OCaml's polymorphic `=`, which also compares regions and notes).
The semantic equality that ignores regions and notes is `SpecTec.Il.Eq`. -/


instance : Inhabited Typ := ⟨.mk .BoolT no_region⟩
instance : Inhabited Exp := ⟨.mk (.BoolE false) no_region default⟩
instance : Inhabited Path := ⟨.mk .RootP no_region default⟩
instance : Inhabited Sym := ⟨.mk .EpsG no_region⟩
instance : Inhabited Arg := ⟨.mk (.ExpA default) no_region⟩
instance : Inhabited Param := ⟨.mk (.TypP default) no_region⟩
instance : Inhabited Prem := ⟨.mk .ElsePr no_region⟩
instance : Inhabited Def := ⟨.mk (.RecD []) no_region⟩
instance : Inhabited Iter := ⟨.List⟩
instance : Inhabited Typ' := ⟨.BoolT⟩
instance : Inhabited Exp' := ⟨.BoolE false⟩
instance : Inhabited Path' := ⟨.RootP⟩
instance : Inhabited Sym' := ⟨.EpsG⟩
instance : Inhabited Arg' := ⟨.ExpA default⟩
instance : Inhabited Param' := ⟨.TypP default⟩
instance : Inhabited Prem' := ⟨.ElsePr⟩
instance : Inhabited Def' := ⟨.RecD []⟩
instance : Inhabited Deftyp' := ⟨.AliasT default⟩
instance : Inhabited Inst' := ⟨.InstD [] [] default⟩
instance : Inhabited Rule' := ⟨.RuleD default [] default default []⟩
instance : Inhabited Clause' := ⟨.DefD [] [] default []⟩
instance : Inhabited Prod' := ⟨.ProdD [] default default []⟩
instance : Inhabited Hintdef' := ⟨.TypH default []⟩

/-! ## Sanity lemmas -/

theorem Exp.eta (e : Exp) : Exp.mk e.it e.at_ e.note = e := by cases e; rfl
theorem Typ.eta (t : Typ) : Typ.mk t.it t.at_ = t := by cases t; rfl
theorem Def.eta (d : Def) : Def.mk d.it d.at_ = d := by cases d; rfl

end SpecTec.Il.Ast
