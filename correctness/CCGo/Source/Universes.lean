import CCGo.Source.Syntax
import CCGo.Source.UniversesLift

namespace CCGo.Source.Universes

universe u v

namespace Sets

-- Closure of one universe is independent of whether it has a successor.
structure Closed (small : Sets.{u} → Prop) : Prop where
  transitive : ∀ {x a}, small a → x.Mem a → small x
  zero : small zero
  singleton : ∀ {x}, small x → small (singleton x)
  pair : ∀ {x y}, small x → small y → small (pair x y)
  power : ∀ {a}, small a → small (power a)
  indexedUnion : ∀ {a f}, small a → (∀ x, x.Mem a → small (f x)) → small (indexedUnion a f)
  lists : ∀ {a}, small a → small (lists a)

theorem liftClosed : Closed (fun a => ∃ x : Sets.{u}, a = lift.{u,v} x) := by
  constructor
  · rintro x _ ⟨a, rfl⟩ h
    obtain ⟨y, _, e⟩ := memLift.mp h
    exact ⟨y, e⟩
  · exact ⟨zero, liftZero.symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨singleton x, (liftSingle x).symm⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨pair x y, (liftPair x y).symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨power a, (liftPower a).symm⟩
  · rintro _ g ⟨a, rfl⟩ hg
    classical
    let f (x : Sets.{u}) :=
      if h : ∃ y : Sets.{u}, g (lift.{u,v} x) = lift.{u,v} y then h.choose else zero
    refine ⟨indexedUnion a f, (liftUnion a f g fun x hx => ?_).symm⟩
    have h := hg (lift.{u,v} x) (liftMem.mpr hx)
    dsimp only [f]
    rw [dif_pos h]
    exact h.choose_spec.symm
  · rintro _ ⟨a, rfl⟩
    exact ⟨lists a, (liftLists a).symm⟩

-- The Boolean-valued proposition objects are subsets of {∅}.
noncomputable def propSort : Sets.{u} := power (singleton zero)

theorem proofZero {p x : Sets.{u}} (hp : p.Mem propSort) (hx : x.Mem p) : x = zero :=
  memSingle.mp (memPower.mp hp x hx)

theorem emptyProp : (zero : Sets.{u}).Mem propSort :=
  memPower.mpr (fun x h => (memZero x h).elim)

theorem Closed.propSmall {small : Sets.{u} → Prop} (h : Closed small) : small propSort :=
  h.power (h.singleton h.zero)

-- A function is represented by the pairs (x, z) with z in its value
-- at x. In particular, a function returning proofs has an empty trace.
noncomputable def trace (a : Sets.{u}) (f : Sets.{u} → Sets.{u}) : Sets.{u} :=
  indexedUnion a (fun x => indexedUnion (f x) (fun z => singleton (pair x z)))

theorem memTrace {a f w} : w.Mem (trace.{u} a f) ↔
    ∃ x, x.Mem a ∧ ∃ z, z.Mem (f x) ∧ w = pair x z := by
  simp only [trace, memUnion, memSingle]

noncomputable def second (p : Sets.{u}) : Sets.{u} := open Classical in
  if h : ∃ z, ∃ x, p = pair x z then h.choose else zero

theorem secondPair (x z : Sets.{u}) : second (pair x z) = z := by
  have h : ∃ w, ∃ y, pair x z = pair y w := ⟨z, x, rfl⟩
  obtain ⟨_, eq⟩ := h.choose_spec
  exact (dif_pos h).trans (pairInj eq).2.symm

noncomputable def applyGraph (g x : Sets.{u}) : Sets.{u} := open Classical in
  indexedUnion g (fun p => if p = pair x (second p) then singleton (second p) else zero)

theorem memApply {g x z : Sets.{u}} : z.Mem (applyGraph g x) ↔ (pair x z).Mem g := by
  classical
  rw [applyGraph, memUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    split at hz
    next e => exact (memSingle.mp hz).symm ▸ e ▸ hp
    next => exact (memZero _ hz).elim
  · intro hp
    exact ⟨pair x z, hp, by simp [secondPair, memSingle]⟩

theorem beta {a f x} (hx : x.Mem a) : applyGraph (trace.{u} a f) x = f x := by
  apply ext
  intro z
  rw [memApply, memTrace]
  constructor
  · rintro ⟨y, _, w, hw, e⟩
    obtain ⟨rfl, rfl⟩ := pairInj e
    exact hw
  · exact fun hz => ⟨x, hx, z, hz, rfl⟩

theorem traceExt {a : Sets.{u}} {f g} (h : ∀ x, x.Mem a → f x = g x) : trace a f = trace a g := by
  apply ext
  intro p
  simp only [memTrace]
  exact exists_congr (fun x => and_congr_right (fun hx => by rw [h x hx]))

noncomputable def support (a : Sets.{u}) (b : Sets.{u} → Sets.{u}) : Sets.{u} :=
  trace a (fun x => indexedUnion (b x) id)

noncomputable def product (a : Sets.{u}) (b : Sets.{u} → Sets.{u}) : Sets.{u} :=
  sep (power (support a b)) (fun g => ∀ x, x.Mem a → (applyGraph g x).Mem (b x))

theorem lamMem {a : Sets.{u}} {f b} (h : ∀ x, x.Mem a → (f x).Mem (b x)) :
    (trace a f).Mem (product a b) := by
  apply memSep.mpr
  constructor
  · apply memPower.mpr
    intro p hp
    obtain ⟨x, hx, z, hz, e⟩ := memTrace.mp hp
    exact memTrace.mpr ⟨x, hx, z, memUnion.mpr ⟨f x, h x hx, hz⟩, e⟩
  · intro x hx
    rw [beta hx]
    exact h x hx

theorem appMem {a : Sets.{u}} {b f x} (hf : f.Mem (product a b)) (hx : x.Mem a) :
    (applyGraph f x).Mem (b x) := (memSep.mp hf).2 x hx

theorem productExt {a : Sets.{u}} {b c} (h : ∀ x, x.Mem a → b x = c x) :
    product a b = product a c := by
  have hs : support a b = support a c := traceExt (fun x hx => by rw [h x hx])
  apply ext
  intro g
  simp only [product, memSep, hs]
  exact and_congr_right (fun _ => ⟨fun f x hx => h x hx ▸ f x hx,
    fun f x hx => (h x hx).symm ▸ f x hx⟩)

theorem propProduct {a : Sets.{u}} {b} (h : ∀ x, x.Mem a → (b x).Mem propSort) :
    (product a b).Mem propSort := by
  apply memPower.mpr
  intro g hg
  apply memSingle.mpr
  apply ext
  intro p
  constructor
  · intro hp
    have hs := memPower.mp (memSep.mp hg).1 p hp
    obtain ⟨x, hx, z, hz, _⟩ := memTrace.mp hs
    obtain ⟨y, hy, hz⟩ := memUnion.mp hz
    exact (memZero z (proofZero (h x hx) hy ▸ hz)).elim
  · exact fun hp => (memZero p hp).elim

theorem Closed.sep {small : Sets.{u} → Prop} (h : Closed small) {a p} (ha : small a) : small (sep a p) :=
  h.transitive (h.power ha) (memPower.mpr (fun _ hx => (memSep.mp hx).1))

theorem Closed.product {small : Sets.{u} → Prop} (h : Closed small) {a b} (ha : small a)
    (hb : ∀ x, x.Mem a → small (b x)) : small (product a b) := by
  apply h.sep
  apply h.power
  unfold support trace
  apply h.indexedUnion ha
  intro x hx
  have hbx := hb x hx
  have hu : small (Sets.indexedUnion (b x) id) :=
    h.indexedUnion hbx (fun _ hy => h.transitive hbx hy)
  exact h.indexedUnion hu (fun _ hz => h.singleton (h.pair (h.transitive ha hx) (h.transitive hu hz)))

end Sets

-- The finite set and tree hierarchy has two transitive data universes
-- in one carrier. It supplies the corresponding closure obligations from
-- SetHierarchy and TreeHierarchy, with the single successor step U0 ∈ U1.
abbrev Value := Sets.{2}

noncomputable def U0 : Value := Sets.lift.{1,2} Sets.universeSet.{0}
noncomputable def U1 : Value := Sets.universeSet.{1}

open Sets in
theorem memU0 {a : Value} : a.Mem U0 ↔ ∃ x : Sets.{0}, a = lift.{0,2} x := by
  rw [U0, memLift]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := memUniverse.mp hy
    exact ⟨x, liftLift x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨lift.{0,1} x, memUniverse.mpr ⟨x, rfl⟩, (liftLift x).symm⟩

theorem memU1 {a : Value} : a.Mem U1 ↔ ∃ x : Sets.{1}, a = Sets.lift.{1,2} x :=
  Sets.memUniverse

theorem U0Closed : Sets.Closed (fun a => a.Mem U0) := by
  simpa only [memU0] using Sets.liftClosed.{0,2}

theorem U1Closed : Sets.Closed (fun a => a.Mem U1) := by
  simpa only [memU1] using Sets.liftClosed.{1,2}

theorem U0InU1 : U0.Mem U1 := memU1.mpr ⟨Sets.universeSet.{0}, rfl⟩

noncomputable def dataSort : Nat → Value
  | 0 => U0
  | _+1 => U1

noncomputable def sort : Nat → Value
  | 0 => Sets.propSort
  | u+1 => dataSort u

theorem sortMem (i : Fin 2) : (sort i.val).Mem (sort (i.val + 1)) := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => exact U0Closed.propSmall
  | succ i =>
    have : i = 0 := by omega
    subst i
    exact U0InU1

theorem dataClosed (i : Nat) : Sets.Closed (fun a => a.Mem (dataSort i)) := by
  cases i with
  | zero => exact U0Closed
  | succ i => exact U1Closed

theorem dataLift {a : Value} {i j} (ha : a.Mem (dataSort i)) (h : i ≤ j) : a.Mem (dataSort j) := by
  cases i <;> cases j
  · exact ha
  · exact U1Closed.transitive U0InU1 ha
  · omega
  · exact ha

theorem piMem {a : Value} {b i j} (ha : a.Mem (sort i)) (hb : ∀ x, x.Mem a → (b x).Mem (sort j)) :
    (Sets.product a b).Mem (sort (piLevel i j)) := by
  cases j with
  | zero => exact Sets.propProduct hb
  | succ j =>
    cases i with
    | zero =>
      simp only [piLevel, Nat.succ_ne_zero, if_false, Nat.zero_max, sort] at *
      exact (dataClosed j).product ((dataClosed j).transitive (dataClosed j).propSmall ha) hb
    | succ i =>
      simp only [piLevel, Nat.succ_ne_zero, if_false, Nat.succ_max_succ, sort] at *
      exact (dataClosed (max i j)).product (dataLift ha (Nat.le_max_left ..))
        (fun x hx => dataLift (hb x hx) (Nat.le_max_right ..))

-- Extending the evaluator's sort function beyond the fragment
-- does not validate any additional sort introduction.
theorem topSortNotMem : ¬ (sort 2).Mem (sort 3) := Sets.notMemSelf U1

end CCGo.Source.Universes
