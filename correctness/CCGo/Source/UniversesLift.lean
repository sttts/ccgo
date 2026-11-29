import CCGo.Source.UniversesSets

namespace CCGo.Source.Universes

universe u v w

namespace Presented

def raise : Presented.{u} → Presented.{max u v}
  | .sup α f => .sup (ULift.{v} α) fun i => raise (f i.down)

theorem raiseBisim {x y : Presented.{u}} :
    Bisimilar (raise.{u,v} x) (raise.{u,v} y) ↔ Bisimilar x y := by
  induction x generalizing y with
  | sup α f ih =>
    cases y with
    | sup β g =>
      constructor
      · rintro ⟨forward, back⟩
        refine ⟨fun a => ?_, fun b => ?_⟩
        · obtain ⟨b, h⟩ := forward (ULift.up a)
          exact ⟨b.down, (ih a).mp h⟩
        · obtain ⟨a, h⟩ := back (ULift.up b)
          exact ⟨a.down, (ih a.down).mp h⟩
      · rintro ⟨forward, back⟩
        refine ⟨fun a => ?_, fun b => ?_⟩
        · obtain ⟨b, h⟩ := forward a.down
          exact ⟨ULift.up b, (ih a.down).mpr h⟩
        · obtain ⟨a, h⟩ := back b.down
          exact ⟨ULift.up a, (ih a).mpr h⟩

theorem raiseRaise (x : Presented.{u}) :
    Bisimilar (raise.{max u v,w} (raise.{u,v} x)) (raise.{u,max v w} x) := by
  induction x with
  | sup α f ih =>
    exact ⟨fun a => ⟨ULift.up a.down.down, ih a.down.down⟩,
      fun a => ⟨ULift.up (ULift.up a.down), ih a.down⟩⟩

end Presented

namespace Sets

def lift (x : Sets.{u}) : Sets.{max u v} :=
  Quotient.liftOn x (fun p => mk (Presented.raise.{u,v} p))
    (fun _ _ h => mkEq.mpr (Presented.raiseBisim.mpr h))

theorem liftInj {a b : Sets.{u}} (h : lift.{u,v} a = lift.{u,v} b) : a = b := by
  cases a using Quotient.ind with
  | _ a =>
    cases b using Quotient.ind with
    | _ b => exact mkEq.mpr (Presented.raiseBisim.mp (mkEq.mp h))

theorem liftLift (x : Sets.{u}) :
    lift.{max u v,w} (lift.{u,v} x) = lift.{u,max v w} x := by
  cases x using Quotient.ind with
  | _ x => exact mkEq.mpr (Presented.raiseRaise x)

theorem memLift {x : Sets.{max u v}} {a : Sets.{u}} :
    x.Mem (lift.{u,v} a) ↔ ∃ y : Sets.{u}, y.Mem a ∧ x = lift.{u,v} y := by
  cases a using Quotient.ind with
  | _ a =>
    cases a with
    | sup α f =>
      change x.Mem (mk (Presented.raise.{u,v} (.sup α f))) ↔ _
      rw [memMk]
      constructor
      · rintro ⟨i, h⟩
        exact ⟨mk (f i.down), memMk.mpr ⟨i.down, rfl⟩, h⟩
      · rintro ⟨y, hy, e⟩
        obtain ⟨i, rfl⟩ := memMk.mp hy
        exact ⟨ULift.up i, e⟩

theorem liftMem {x a : Sets.{u}} : (lift.{u,v} x).Mem (lift.{u,v} a) ↔ x.Mem a :=
  memLift.trans ⟨fun ⟨_, hy, e⟩ => liftInj e ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem liftZero : lift.{u,v} zero = zero := by
  apply ext
  intro x
  rw [memLift]
  constructor
  · rintro ⟨y, hy, _⟩
    exact (memZero y hy).elim
  · intro hx
    exact (memZero x hx).elim

theorem liftSingle (a : Sets.{u}) : lift.{u,v} (singleton a) = singleton (lift.{u,v} a) := by
  apply ext
  intro x
  rw [memLift, memSingle]
  exact ⟨fun ⟨_, hy, e⟩ => e.trans (congrArg lift (memSingle.mp hy)),
    fun e => ⟨a, memSingle.mpr rfl, e⟩⟩

theorem liftDouble (a b : Sets.{u}) :
    lift.{u,v} (double a b) = double (lift.{u,v} a) (lift.{u,v} b) := by
  apply ext
  intro x
  rw [memLift, memDouble]
  constructor
  · rintro ⟨_, hm, rfl⟩
    exact (memDouble.mp hm).imp (congrArg lift) (congrArg lift)
  · rintro (e | e)
    · exact ⟨a, memDouble.mpr (Or.inl rfl), e⟩
    · exact ⟨b, memDouble.mpr (Or.inr rfl), e⟩

theorem liftPair (a b : Sets.{u}) :
    lift.{u,v} (pair a b) = pair (lift.{u,v} a) (lift.{u,v} b) := by
  simp only [pair, liftDouble, liftSingle]

theorem liftSubset {a : Sets.{u}} {b : Sets.{max u v}}
    (h : ∀ x : Sets.{max u v}, x.Mem b → x.Mem (lift.{u,v} a)) :
    lift.{u,v} (sep a fun x => (lift.{u,v} x).Mem b) = b := by
  apply ext
  intro x
  rw [memLift]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (memSep.mp hy).2
  · intro hx
    obtain ⟨y, hy, rfl⟩ := memLift.mp (h _ hx)
    exact ⟨y, memSep.mpr ⟨hy, hx⟩, rfl⟩

theorem liftPower (a : Sets.{u}) : lift.{u,v} (power a) = power (lift.{u,v} a) := by
  apply ext
  intro b
  rw [memLift, memPower]
  constructor
  · rintro ⟨s, hs, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := memLift.mp hx
    exact liftMem.mpr (memPower.mp hs y hy)
  · intro h
    refine ⟨sep a fun x => (lift.{u,v} x).Mem b, memPower.mpr ?_, (liftSubset h).symm⟩
    exact fun _ hx => (memSep.mp hx).1

theorem liftUnion (a : Sets.{u}) (f : Sets.{u} → Sets.{u}) (g : Sets.{max u v} → Sets.{max u v})
    (h : ∀ x : Sets.{u}, x.Mem a → lift.{u,v} (f x) = g (lift.{u,v} x)) :
    lift.{u,v} (indexedUnion a f) = indexedUnion (lift.{u,v} a) g := by
  apply ext
  intro z
  rw [memLift, memUnion]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hf⟩ := memUnion.mp hy
    exact ⟨lift.{u,v} x, liftMem.mpr hx, h x hx ▸ liftMem.mpr hf⟩
  · rintro ⟨x, hx, hz⟩
    obtain ⟨y, hy, rfl⟩ := memLift.mp hx
    rw [← h y hy] at hz
    obtain ⟨p, hp, rfl⟩ := memLift.mp hz
    exact ⟨p, memUnion.mpr ⟨y, hy, hp⟩, rfl⟩

theorem liftPath (xs : List Sets.{u}) :
    lift.{u,v} (path xs) = path (xs.map lift.{u,v}) := by
  induction xs with
  | nil => exact liftZero
  | cons a xs ih => simp only [path, List.map_cons, liftPair, ih]

theorem liftLists (a : Sets.{u}) : lift.{u,v} (lists a) = lists (lift.{u,v} a) := by
  apply ext
  intro x
  rw [memLift, memLists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨ys, hm, rfl⟩ := memLists.mp hy
    refine ⟨ys.map lift, fun z hz => ?_, liftPath ys⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hz
    exact liftMem.mpr (hm _ ht)
  · rintro ⟨xs, h, rfl⟩
    have represent : ∃ is : List Sets.{u}, (∀ x ∈ is, x.Mem a) ∧ xs = is.map lift.{u,v} := by
      induction xs with
      | nil => exact ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩
      | cons x xs ih =>
        obtain ⟨i, hm, hi⟩ := memLift.mp (h x (List.mem_cons_self ..))
        obtain ⟨is, his, hs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: is, fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hm) (his z),
          by simp only [List.map_cons, ← hi, ← hs]⟩
    obtain ⟨is, hi, rfl⟩ := represent
    exact ⟨path is, memLists.mpr ⟨is, hi, rfl⟩, (liftPath is).symm⟩

-- All sets represented over the smaller Lean universe form a set
-- in the successor universe. Membership here is a bound on the
-- indexing types throughout the set, rather than a finite rank bound.
noncomputable def universeSet : Sets.{u+1} := collect lift.{u,u+1}

theorem memUniverse {a : Sets.{u+1}} :
    a.Mem universeSet.{u} ↔ ∃ x : Sets.{u}, a = lift.{u,u+1} x := memCollect

end Sets
end CCGo.Source.Universes
