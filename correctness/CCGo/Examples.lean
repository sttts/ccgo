import CCGo.Dependent
import CCGo.Logic
import CCGo.Recursion
import CCGo.Positive

namespace CCGo.Examples

open Inductive Logic

-- forall Q, (forall P, P) -> Q. Instantiate the inner proof with the
-- proposition bound by the outer quantifier.
example : Derives ([] : List (Formula.{0} 0))
    (.allProp (.imp (.allProp (.var none)) (.var none))) :=
  .propI (.impI (.propE (b := .var none) (.hyp (.head _)) (.var (n := 1) none)))

example : Derives ([] : List (Formula.{0} 0)) (.allProp (.imp (.var none) (.var none))) :=
  .propI (.impI (.hyp (.head _)))

-- The tutorial's commutativity of conjunction, for any two open formulas.
example (p q : Formula n) : Derives [] (.imp (.and p q) (.and q p)) :=
  .impI (.pair (.snd (.hyp (.head _))) (.fst (.hyp (.head _))))

-- A real empty fiber. One constructor returns false, so true is disjoint.
def onlyFalse : Signature Bool where
  Tag := Unit
  Payload := fun _ => Unit
  result := fun _ _ => false
  Child := fun _ _ => Empty
  childIndex := fun _ _ j => nomatch j

theorem trueExcluded (c : onlyFalse.Tag) : Excluded onlyFalse true c :=
  excludeByObservation c true ⟨fun _ b => b, fun _ => rfl, fun _ => rfl⟩

example (w : Data onlyFalse true) : False := emptyData trueExcluded w
example : ¬ Derives ([] : List (Formula.{0} 0)) (.atom (Evidence onlyFalse true)) :=
  emptySumConsistent trueExcluded

-- Both constructors are proofs of Bit b. After n := false the result index
-- of Found coincides definitionally with the target, including its proof.
inductive Bit (b : Bool) : Prop where
  | left : Unit → Bit b
  | right : Unit → Bit b

abbrev Index := (b : Bool) ×' Bit b

def mark : Signature Index where
  Tag := Unit
  Payload := fun _ => Bool
  result := fun _ n => ⟨!n, .left ()⟩
  Child := fun _ _ => Empty
  childIndex := fun _ _ j => nomatch j

def target : Index := ⟨true, .right ()⟩

theorem found : Derives ([] : List (Formula.{0} 0)) (.atom (Evidence mark target)) :=
  .ctor (σ := mark) () false (fun j => nomatch j)

theorem foundCannotBeExcluded : ¬ Excluded mark target () := fun exclude => exclude false rfl

theorem noEmptySwitch :
    ¬ Derives ([] : List (Formula.{0} 0)) (.imp (.atom (Evidence mark target)) .bot) :=
  fun absurd => consistent (.impE absurd found)

-- Vec A n, with a stored tail at index n inside a constructor returning n+1.
def vecFields (A : Type) : Bool → Payload Nat
  | false => .field Unit
  | true => .sigma Nat (fun n => .sigma A (fun _ => .child n))

def vec (A : Type) : Signature Nat :=
  Payload.signature Bool (vecFields A) (fun c => match c with
    | false => fun _ => 0
    | true => fun s => s.1 + 1)

def nilVec (A : Type) : Data (vec A) 0 := .node (σ := vec A) false () (fun j => nomatch j)

def consVec (a : A) (tail : Data (vec A) n) : Data (vec A) (n+1) :=
  .node (σ := vec A) true ⟨n, a, .unit⟩ (fun _ => tail)

theorem tailDecreases (a : A) (tail : Data (vec A) n) :
    Below (vec A) ⟨n, tail⟩ ⟨n+1, consVec a tail⟩ :=
  .single ⟨.unit, rfl⟩

-- The generic Mk constructor stores one payload of arbitrary type, including
-- a record. Its eliminator computes at that same type after instantiation.
def box (A : Type u) : Signature Unit where
  Tag := Unit
  Payload := fun _ => A
  result := fun _ _ => ()
  Child := fun _ _ => Empty
  childIndex := fun _ _ j => nomatch j

def pack {A : Type u} (a : A) : Data (box A) () := .node () a (fun j => nomatch j)

def unpack {A : Type u} (x : Data (box A) ()) : A :=
  match x with | .node _ a _ => a

theorem boxIota {A : Type u} (a : A) : unpack (pack a) = a := rfl

theorem boxLaw {A : Type u} (a : A) (P : A → Prop) (p : P a) : P (unpack (pack a)) := p

structure Inner where
  pad : Int
  flag : Bool
structure Middle where
  first : Inner
  flag : Bool
structure Outer where
  x : Middle

def value : Outer := ⟨⟨⟨0, true⟩, false⟩⟩
def claim (o : Outer) : Prop := if o.x.flag then False else True

example : claim (unpack (pack value)) := boxLaw value claim True.intro
example : unpack (pack value) = value := rfl
example : (unpack (pack value)).x.flag = false := rfl

end CCGo.Examples
