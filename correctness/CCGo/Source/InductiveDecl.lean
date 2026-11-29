import CCGo.Source.InductiveProps

namespace CCGo.Source

-- A normalized source declaration. The shape includes the constructor tag
-- and its nonrecursive fields. A recursive field is stored as a function
-- from its positions to members of the family at the corresponding indices.
inductive FamilyKind where
  | data (level : Nat)
  | prop

def FamilyKind.level : FamilyKind → Nat
  | .data k => k + 1
  | .prop => 0

def FamilyKind.Eliminates : FamilyKind → Nat → Prop
  | .data _, _ => True
  | .prop, k => k = 0

structure InductiveDecl (X : Type) where
  kind : FamilyKind
  indexLevel : Nat
  shapeLevel : Nat
  shapeSort : Nat
  positionSort : Nat
  indices : Term X
  shapes : Term X
  positions : Term (Option X)
  result : Term (Option X)
  next : Term (Option (Option X))

namespace InductiveDecl
open Term

-- Every expression is scoped in the old context (with local field/position
-- binders as appropriate). There is no name for the new family in that scope.
structure WF (Γ : Ctx X) (d : InductiveDecl X) : Prop where
  size : ∀ k, d.kind = .data k → d.shapeLevel = k
  shapesSmall : d.shapeSort ≤ d.shapeLevel + 1
  positionsSmall : d.positionSort ≤ d.shapeLevel + 1
  indices : Typing Γ d.indices (.sort d.indexLevel)
  shapes : Typing Γ d.shapes (.sort d.shapeSort)
  positions : Typing (bind Γ d.shapes) d.positions (.sort d.positionSort)
  result : Typing (bind Γ d.shapes) d.result (d.indices.ren some)
  next : Typing (bind (bind Γ d.shapes) d.positions) d.next ((d.indices.ren some).ren some)

def ren (d : InductiveDecl X) (f : X → Y) : InductiveDecl Y where
  kind := d.kind
  indexLevel := d.indexLevel
  shapeLevel := d.shapeLevel
  shapeSort := d.shapeSort
  positionSort := d.positionSort
  indices := d.indices.ren f
  shapes := d.shapes.ren f
  positions := d.positions.ren (Option.map f)
  result := d.result.ren (Option.map f)
  next := d.next.ren (Option.map (Option.map f))

def familyType (d : InductiveDecl X) : Term X := .pi d.indices (.sort d.kind.level)

-- The following domains are scoped under the constructor shape binder.
def childType (d : InductiveDecl X) (F : Term X) : Term (Option X) :=
  .pi d.positions (.app ((F.ren some).ren some) d.next)

def ctorType (d : InductiveDecl X) (F : Term X) : Term X :=
  .pi d.shapes (.pi (d.childType F) (.app ((F.ren some).ren some) (d.result.ren some)))

def motiveType (d : InductiveDecl X) (F : Term X) (level : Nat) : Term X :=
  .pi d.indices (.pi (.app (F.ren some) (.var none)) (.sort level))

-- Tabulate the induction hypotheses at the same positions and indices
-- as the recursive fields.
def hypothesisType (d : InductiveDecl X) (P : Term X) : Term (Option (Option X)) :=
  let old := fun x : X => some (some (some x))
  .pi (d.positions.ren some) (.app (.app (P.ren old) (d.next.ren (Option.map some)))
    (.app (.var (some none)) (.var none)))

def branchType (d : InductiveDecl X) (F C P : Term X) : Term X :=
  let old := fun x : X => some (some (some x))
  let shape : Term (Option (Option (Option X))) := .var (some (some none))
  let children : Term (Option (Option (Option X))) := .var (some none)
  .pi d.shapes (.pi (d.childType F) (.pi (d.hypothesisType P)
    (.app (.app (P.ren old) ((d.result.ren some).ren some))
      (.app (.app (C.ren old) shape) children))))

def recResult (d : InductiveDecl X) (F P : Term X) : Term X :=
  .pi d.indices (.pi (.app (F.ren some) (.var none))
    (.app (.app ((P.ren some).ren some) (.var (some none))) (.var none)))

def recType (d : InductiveDecl X) (F C : Term X) (level : Nat) : Term X :=
  let d' := d.ren some
  let F' := F.ren some
  .pi (d.motiveType F level) (.pi (d'.branchType F' (C.ren some) (.var none))
    ((d'.ren some).recResult (F'.ren some) (.var (some none))))

-- One family name, a constructor dispatcher, and a specialization of .Rec.
-- The binding types are generated from the same signature.
def familyCtx (d : InductiveDecl X) (Γ : Ctx X) : Ctx (Option X) :=
  bind Γ d.familyType

def ctorBinding (d : InductiveDecl X) : Term (Option X) :=
  (d.ren some).ctorType (.var none)

def ctorCtx (d : InductiveDecl X) (Γ : Ctx X) : Ctx (Option (Option X)) :=
  bind (d.familyCtx Γ) d.ctorBinding

def recBinding (d : InductiveDecl X) (level : Nat) : Term (Option (Option X)) :=
  ((d.ren some).ren some).recType (.var (some none)) (.var none) level

def recCtx (d : InductiveDecl X) (Γ : Ctx X) (level : Nat) : Ctx (Option (Option (Option X))) :=
  bind (d.ctorCtx Γ) (d.recBinding level)

structure Admissible (Γ : Ctx X) (d : InductiveDecl X) (level : Nat) : Prop where
  wf : d.WF Γ
  eliminates : d.kind.Eliminates level

def signature (d : InductiveDecl X) (M : Model V) (ρ : X → V) : SignatureValue V where
  indices := M.eval d.indices ρ
  shapes := M.eval d.shapes ρ
  children a := M.eval d.positions (extend a ρ)
  result a := M.eval d.result (extend a ρ)
  next a j := M.eval d.next (extend j (extend a ρ))

end InductiveDecl
end CCGo.Source
