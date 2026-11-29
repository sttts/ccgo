import CCGo.Source.Universes
import CCGo.Source.Elimination

namespace CCGo.Source.Universes

open Sets

-- A tree is given by a shape and one subtree per position of that shape.
-- Collecting the labels at finite paths fits its extensional code into
-- a small power set even when the branching is not finite.
namespace ConcreteTree

abbrev Member (a : Value) := {x : Value // x.Mem a}

inductive Tree (d : SignatureValue Value) : Type 3 where
  | node (a : Member d.shapes) (children : Member (d.children a.val) → Tree d)

def root : Tree d → Value
  | .node a _ => a.val

def Valid (d : SignatureValue Value) : Tree d → Prop
  | .node a children => ∀ j, d.result (root (children j)) = d.next a.val j.val ∧ Valid d (children j)

-- A path is certified with one position-membership proof for each edge.
inductive Trail (d : SignatureValue Value) : Tree d → List Value → Value → Prop where
  | here (a : Member d.shapes) (children) : Trail d (.node a children) [] a.val
  | down {a : Member d.shapes} {children} {p : List Value} (j : Member (d.children a.val)) :
      Trail d (children j) p label → Trail d (.node a children) (j.val :: p) label

theorem Trail.atRoot {t : Tree d} : Trail d t [] a ↔ a = root t := by
  constructor
  · intro h
    cases h with
    | here => rfl
  · intro h
    cases t with
    | node shape children =>
      change a = shape.val at h
      subst a
      exact .here shape children

theorem Trail.atChild {a : Member d.shapes} {children : Member (d.children a.val) → Tree d}
    {p : List Value} (j : Member (d.children a.val)) :
    Trail d (.node a children) (j.val :: p) label ↔ Trail d (children j) p label := by
  constructor
  · intro h
    generalize hp : j.val :: p = trail at h
    cases h with
    | here => cases hp
    | down k h =>
      obtain ⟨head, rfl⟩ := List.cons.inj hp
      have e : j = k := Subtype.ext head
      exact e.symm ▸ h
  · exact .down j

theorem ext {t u : Tree d} (h : ∀ p a, Trail d t p a ↔ Trail d u p a) : t = u := by
  induction t generalizing u with
  | node a children ih =>
    cases u with
    | node b other =>
      have e : a = b := Subtype.ext (Trail.atRoot.mp ((h [] a.val).mp (.here a children)))
      subst b
      congr 1
      funext j
      apply ih j
      intro p label
      exact (Trail.atChild j).symm.trans ((h (j.val :: p) label).trans (Trail.atChild j))

theorem pathInj {xs ys : List Value} (eq : Sets.path xs = Sets.path ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (pairNeZero y (Sets.path ys) eq.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (pairNeZero x (Sets.path xs) eq).elim
    | cons y ys =>
      obtain ⟨rfl, tail⟩ := pairInj eq
      exact congrArg (List.cons x) (ih tail)

noncomputable def bound (d : SignatureValue Value) : Value :=
  (lists (indexedUnion d.shapes d.children)).indexedUnion fun p =>
    d.shapes.indexedUnion fun a => singleton (pair p a)

theorem trailBound (h : Trail d t p a) :
    (Sets.path p).Mem (lists (indexedUnion d.shapes d.children)) ∧ a.Mem d.shapes := by
  induction h with
  | here shape _ => exact ⟨nilMem _, shape.property⟩
  | @down _ shape _ _ j _ ih =>
    exact ⟨consMem (memUnion.mpr ⟨shape.val, shape.property, j.property⟩) ih.1, ih.2⟩

noncomputable def code (d : SignatureValue Value) (t : Tree d) : Value :=
  sep (bound d) (fun x => ∃ p a, Trail d t p a ∧ x = pair (Sets.path p) a)

theorem observe {t : Tree d} {p} {a : Value} :
    (pair (Sets.path p) a).Mem (code d t) ↔ Trail d t p a := by
  constructor
  · intro h
    obtain ⟨q, b, hb, eq⟩ := (memSep.mp h).2
    obtain ⟨hq, rfl⟩ := pairInj eq
    exact pathInj hq ▸ hb
  · intro h
    obtain ⟨hp, ha⟩ := trailBound h
    exact memSep.mpr ⟨memUnion.mpr ⟨_, hp, memUnion.mpr ⟨a, ha, memSingle.mpr rfl⟩⟩, p, a, h, rfl⟩

theorem codeInj {t u : Tree d} (h : code d t = code d u) : t = u := by
  apply ext
  intro p a
  rw [← observe, ← observe, h]

noncomputable def fiber (d : SignatureValue Value) (i : Value) : Value :=
  sep (power (bound d)) (fun x => ∃ t : Tree d, Valid d t ∧ d.result (root t) = i ∧ x = code d t)

theorem memFiber {d : SignatureValue Value} {i x} :
    x.Mem (fiber d i) ↔ ∃ t : Tree d, Valid d t ∧ d.result (root t) = i ∧ x = code d t := by
  constructor
  · exact fun h => (memSep.mp h).2
  · rintro ⟨t, hv, hi, rfl⟩
    exact memSep.mpr ⟨memPower.mpr (fun _ h => (memSep.mp h).1), t, hv, hi, rfl⟩

theorem fiberSmall {d : SignatureValue Value} {small : Value → Prop} (closed : Closed small)
    (ha : small d.shapes) (hb : ∀ a, a.Mem d.shapes → small (d.children a)) (i : Value) :
    small (fiber d i) := by
  have paths := closed.lists (closed.indexedUnion ha hb)
  have smallBound : small (bound d) :=
    closed.indexedUnion paths (fun _ hp => closed.indexedUnion ha (fun _ hx =>
      closed.singleton (closed.pair (closed.transitive paths hp) (closed.transitive ha hx))))
  exact closed.sep (closed.power smallBound)

theorem fiberInDataSort {d : SignatureValue Value} {k} (ha : d.shapes.Mem (dataSort k))
    (hb : ∀ a, a.Mem d.shapes → (d.children a).Mem (dataSort k)) (i : Value) :
    (fiber d i).Mem (dataSort k) :=
  fiberSmall (dataClosed k) ha hb i

theorem fiberIntro {t : Tree d} (h : Valid d t) :
    (code d t).Mem (fiber d (d.result (root t))) :=
  memFiber.mpr ⟨t, h, rfl, rfl⟩

noncomputable def recover {d : SignatureValue Value} {i x : Value} (hx : x.Mem (fiber d i)) : Tree d :=
  (memFiber.mp hx).choose

theorem recovered {d : SignatureValue Value} {i x : Value} (hx : x.Mem (fiber d i)) :
    Valid d (recover hx) ∧ d.result (root (recover hx)) = i ∧ x = code d (recover hx) :=
  (memFiber.mp hx).choose_spec

theorem recoverCode {t : Tree d} {i : Value} (hx : (code d t).Mem (fiber d i)) : recover hx = t :=
  codeInj (recovered hx).2.2.symm

-- Branches receive the encoded child values and induction results as Lean
-- functions on positions. The recursor's input and result are set values.
abbrev Branch (d : SignatureValue Value) :=
  (a : Member d.shapes) → (Member (d.children a.val) → Value) →
    (Member (d.children a.val) → Value) → Value

noncomputable def fold (b : Branch d) : Tree d → Value
  | .node a children => b a (fun j => code d (children j)) (fun j => fold b (children j))

def BranchOK (R : Value → Value → Value) (b : Branch d) : Prop :=
  ∀ (a : Member d.shapes) (children : Member (d.children a.val) → Tree d), Valid d (.node a children) →
    ∀ ih, (∀ j, (ih j).Mem (R (d.next a.val j.val) (code d (children j)))) →
      (b a (fun j => code d (children j)) ih).Mem (R (d.result a.val) (code d (.node a children)))

theorem foldMem {R : Value → Value → Value} {b : Branch d} (step : BranchOK R b)
    (t : Tree d) (hv : Valid d t) : (fold b t).Mem (R (d.result (root t)) (code d t)) := by
  induction t with
  | node a children ih =>
    apply step a children hv
    intro j
    rw [← (hv j).1]
    exact ih j (hv j).2

noncomputable def recValue (b : Branch d) {i x : Value} (hx : x.Mem (fiber d i)) : Value :=
  fold b (recover hx)

theorem recValueMem {R : Value → Value → Value} {b : Branch d} {i x : Value}
    (hx : x.Mem (fiber d i)) (step : BranchOK R b) : (recValue b hx).Mem (R i x) := by
  obtain ⟨valid, index, encoded⟩ := recovered hx
  simpa only [recValue, index, ← encoded] using foldMem step (recover hx) valid

theorem childFiber {a : Member d.shapes} {children : Member (d.children a.val) → Tree d}
    (hv : Valid d (.node a children)) (j : Member (d.children a.val)) :
    (code d (children j)).Mem (fiber d (d.next a.val j.val)) :=
  (hv j).1 ▸ fiberIntro (hv j).2

theorem recValueIota {a : Member d.shapes} {children : Member (d.children a.val) → Tree d} (b : Branch d)
    (hv : Valid d (.node a children)) :
    recValue b (fiberIntro hv) =
      b a (fun j => code d (children j)) (fun j => recValue b (childFiber hv j)) := by
  simp only [recValue, recoverCode, fold]

theorem excluded {d : SignatureValue Value} {i : Value}
    (h : ∀ a, a.Mem d.shapes → d.result a ≠ i) (x : Value) : ¬ x.Mem (fiber d i) := by
  intro hx
  obtain ⟨t, _, hi, _⟩ := memFiber.mp hx
  cases t with
  | node a _ => exact h a.val a.property hi

end ConcreteTree
end CCGo.Source.Universes
