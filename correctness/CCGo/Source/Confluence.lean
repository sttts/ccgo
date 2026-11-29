import CCGo.Source.Reduction

namespace CCGo.Source
open Term

-- A raw step contracts one beta or zeta redex anywhere, including in a
-- type annotation. There are no typing, conversion or strategy premises.
inductive Red : {X : Type} → Term X → Term X → Prop where
  | head : Contract t u → Red t u
  | piDomain : Red a a' → Red (.pi a b) (.pi a' b)
  | piBody : Red b b' → Red (.pi a b) (.pi a b')
  | lamDomain : Red a a' → Red (.lam a t) (.lam a' t)
  | lamBody : Red t t' → Red (.lam a t) (.lam a t')
  | fn : Red f f' → Red (.app f x) (.app f' x)
  | arg : Red x x' → Red (.app f x) (.app f x')
  | letType : Red a a' → Red (.letE a x t) (.letE a' x t)
  | letVal : Red x x' → Red (.letE a x t) (.letE a x' t)
  | letBody : Red t t' → Red (.letE a x t) (.letE a x t')

inductive Many (R : α → α → Prop) : α → α → Prop where
  | refl : Many R a a
  | head : R a b → Many R b c → Many R a c

namespace Many

theorem one (h : R x y) : Many R x y := .head h .refl

theorem trans (h : Many R x y) (g : Many R y z) : Many R x z := by
  induction h with
  | refl => exact g
  | head h _ ih => exact .head h (ih g)

theorem map {R : α → α → Prop} {S : β → β → Prop} (h : Many R x y) (f : α → β) (step : ∀ {a b}, R a b → S (f a) (f b)) :
    Many S (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact .head (step h) ih

theorem flat (h : Many R x y) (step : ∀ {a b}, R a b → Many S a b) : Many S x y := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact (step h).trans ih

end Many

-- Parallel reduction may leave a redex in place, or contract it while also
-- reducing its surviving components.
inductive Par : {X : Type} → Term X → Term X → Prop where
  | var (x : X) : Par (.var x) (.var x)
  | sort (i : Nat) : Par (.sort i) (.sort i)
  | pi : Par a a' → Par b b' → Par (.pi a b) (.pi a' b')
  | lam : Par a a' → Par t t' → Par (.lam a t) (.lam a' t')
  | app : Par f f' → Par x x' → Par (.app f x) (.app f' x')
  | letE : Par a a' → Par x x' → Par b b' → Par (.letE a x b) (.letE a' x' b')
  | beta : Par b b' → Par x x' → Par (.app (.lam a b) x) (b'.inst x')
  | zeta : Par b b' → Par x x' → Par (.letE a x b) (b'.inst x')

namespace Par

theorem same (t : Term X) : Par t t := by induction t <;> constructor <;> assumption

theorem rename {t u : Term X} (p : Par t u) (r : X → Y) : Par (t.ren r) (u.ren r) := by
  induction p generalizing Y with
  | var | sort => constructor
  | pi _ _ ha hb => exact .pi (ha _) (hb _)
  | lam _ _ ha hb => exact .lam (ha _) (hb _)
  | app _ _ hf hx => exact .app (hf _) (hx _)
  | letE _ _ _ ha hx hb => exact .letE (ha _) (hx _) (hb _)
  | beta _ _ hb hx => rw [instRen]; exact .beta (hb _) (hx _)
  | zeta _ _ hb hx => rw [instRen]; exact .zeta (hb _) (hx _)

theorem substitute {t u : Term X} (p : Par t u) (r s : X → Term Y) (h : ∀ x, Par (r x) (s x)) :
    Par (t.sub r) (u.sub s) := by
  have lift {X Y : Type} {r s : X → Term Y} (h : ∀ x, Par (r x) (s x)) :
      ∀ i, Par (liftSub r i) (liftSub s i) := Option.rec (.var none) (fun x => (h x).rename some)
  induction p generalizing Y with
  | var x => exact h x
  | sort => constructor
  | pi _ _ ha hb => exact .pi (ha r s h) (hb _ _ (lift h))
  | lam _ _ ha hb => exact .lam (ha r s h) (hb _ _ (lift h))
  | app _ _ hf hx => exact .app (hf r s h) (hx r s h)
  | letE _ _ _ ha hx hb => exact .letE (ha r s h) (hx r s h) (hb _ _ (lift h))
  | beta _ _ hb hx => rw [instSub]; exact .beta (hb _ _ (lift h)) (hx r s h)
  | zeta _ _ hb hx => rw [instSub]; exact .zeta (hb _ _ (lift h)) (hx r s h)

theorem inst (hb : Par b b') (hx : Par x x') : Par (b.inst x) (b'.inst x') :=
  hb.substitute _ _ (Option.rec hx (fun i => .var i))

theorem toMany (p : Par t u) : Many Red t u := by
  induction p with
  | var | sort => exact .refl
  | pi _ _ ha hb => exact (ha.map (S := Red) (Term.pi · _) (Red.piDomain ·)).trans (hb.map (S := Red) (Term.pi _ ·) (Red.piBody ·))
  | lam _ _ ha hb => exact (ha.map (S := Red) (Term.lam · _) (Red.lamDomain ·)).trans (hb.map (S := Red) (Term.lam _ ·) (Red.lamBody ·))
  | app _ _ hf hx => exact (hf.map (S := Red) (Term.app · _) (Red.fn ·)).trans (hx.map (S := Red) (Term.app _ ·) (Red.arg ·))
  | letE _ _ _ ha hx hb =>
    exact (ha.map (S := Red) (Term.letE · _ _) (Red.letType ·)).trans
      ((hx.map (S := Red) (Term.letE _ · _) (Red.letVal ·)).trans (hb.map (S := Red) (Term.letE _ _ ·) (Red.letBody ·)))
  | beta _ _ hb hx =>
    exact (hb.map (S := Red) (fun t => Term.app (Term.lam _ t) _) (fun h => Red.fn (.lamBody h))).trans
      ((hx.map (S := Red) (Term.app _ ·) (Red.arg ·)).trans (Many.one (Red.head (.beta _ _ _))))
  | zeta _ _ hb hx =>
    exact (hb.map (S := Red) (Term.letE _ _ ·) (Red.letBody ·)).trans
      ((hx.map (S := Red) (Term.letE _ · _) (Red.letVal ·)).trans (Many.one (Red.head (.zeta _ _ _))))

theorem ofRed (r : Red t u) : Par t u := by
  induction r with
  | head h =>
    cases h with
    | beta => exact .beta (same _) (same _)
    | zeta => exact .zeta (same _) (same _)
  | piDomain _ h => exact .pi h (same _)
  | piBody _ h => exact .pi (same _) h
  | lamDomain _ h => exact .lam h (same _)
  | lamBody _ h => exact .lam (same _) h
  | fn _ h => exact .app h (same _)
  | arg _ h => exact .app (same _) h
  | letType _ h => exact .letE h (same _) (same _)
  | letVal _ h => exact .letE (same _) h (same _)
  | letBody _ h => exact .letE (same _) (same _) h

-- Develop the redexes present in the input. A newly exposed redex may remain.
private structure Development (X : Type) where
  term : Term X
  applyTo : Term X → Term X

private def ordinary (t : Term X) : Development X := ⟨t, .app t⟩

private def compute : Term X → Development X
  | .var x => ordinary (.var x)
  | .sort i => ordinary (.sort i)
  | .pi a b => ordinary (.pi (compute a).term (compute b).term)
  | .lam a t => ⟨.lam (compute a).term (compute t).term, (compute t).term.inst⟩
  | .app f x => ordinary ((compute f).applyTo (compute x).term)
  | .letE _ x b => ordinary ((compute b).term.inst (compute x).term)

def develop (t : Term X) : Term X := (compute t).term

theorem triangle (p : Par t u) : Par u (develop t) := by
  induction p with
  | var => exact .var _
  | sort => exact .sort _
  | pi _ _ ha hb => exact .pi ha hb
  | lam _ _ ha hb => exact .lam ha hb
  | letE _ _ _ _ hx hb => exact .zeta hb hx
  | beta _ _ hb hx | zeta _ _ hb hx => exact hb.inst hx
  | @app _ f _ _ _ hf _ ihf ihx =>
    cases f with
    | lam a body =>
      cases hf with
      | lam =>
        cases ihf with
        | lam _ ib => exact .beta ib ihx
    | var | sort | pi | app | letE => exact .app ihf ihx

theorem strip (h : Many Par t u) (p : Par t v) : ∃ w, Par u w ∧ Many Par v w := by
  induction h generalizing v with
  | refl => exact ⟨_, p, .refl⟩
  | head h _ ih =>
    obtain ⟨w, hw, chain⟩ := ih h.triangle
    exact ⟨w, hw, .head p.triangle chain⟩

theorem join (h : Many Par t u) (g : Many Par t v) : ∃ w, Many Par u w ∧ Many Par v w := by
  induction h generalizing v with
  | refl => exact ⟨_, g, .refl⟩
  | head p _ ih =>
    obtain ⟨w, pv, chain⟩ := strip g p
    obtain ⟨z, uz, wz⟩ := ih chain
    exact ⟨z, uz, .head pv wz⟩

end Par

theorem confluence (left : Many Red t u) (right : Many Red t v) : ∃ w, Many Red u w ∧ Many Red v w := by
  obtain ⟨w, hu, hv⟩ := Par.join (left.flat (fun s => .one (Par.ofRed s)))
    (right.flat (fun s => .one (Par.ofRed s)))
  exact ⟨w, hu.flat Par.toMany, hv.flat Par.toMany⟩

-- This equivalence contains only computational beta/zeta steps. The source
-- Equal judgment also equates proofs of the same proposition.
inductive ComputationalEq : Term X → Term X → Prop where
  | refl : ComputationalEq t t
  | red : Red t u → ComputationalEq t u
  | sym : ComputationalEq t u → ComputationalEq u t
  | trans : ComputationalEq t u → ComputationalEq u v → ComputationalEq t v

namespace ComputationalEq

theorem ofMany (h : Many Red t u) : ComputationalEq t u := by
  induction h with
  | refl => exact .refl
  | head h _ ih => exact .trans (.red h) ih

theorem common (h : ComputationalEq t u) : ∃ w, Many Red t w ∧ Many Red u w := by
  induction h with
  | refl => exact ⟨_, .refl, .refl⟩
  | red h => exact ⟨_, .one h, .refl⟩
  | sym _ ih => obtain ⟨w, h, g⟩ := ih; exact ⟨w, g, h⟩
  | trans _ _ left right =>
    obtain ⟨v, lv, mv⟩ := left
    obtain ⟨w, mw, rw⟩ := right
    obtain ⟨z, vz, wz⟩ := confluence mv mw
    exact ⟨z, lv.trans vz, rw.trans wz⟩

private theorem piStep (h : Red t u) (eq : t = .pi a b) :
    ∃ c d, u = .pi c d ∧ Many Red a c ∧ Many Red b d := by
  subst t
  cases h with
  | head h => cases h
  | piDomain h => exact ⟨_, _, rfl, .one h, .refl⟩
  | piBody h => exact ⟨_, _, rfl, .refl, .one h⟩

private theorem piMany (h : Many Red t u) (eq : t = .pi a b) :
    ∃ c d, u = .pi c d ∧ Many Red a c ∧ Many Red b d := by
  induction h generalizing a b with
  | refl => exact ⟨a, b, eq, .refl, .refl⟩
  | head step _ ih =>
    obtain ⟨c, d, e, ac, bd⟩ := piStep step eq
    obtain ⟨f, g, e', cf, dg⟩ := ih e
    exact ⟨f, g, e', ac.trans cf, bd.trans dg⟩

theorem piInjective (h : ComputationalEq (.pi a b) (.pi c d)) :
    ComputationalEq a c ∧ ComputationalEq b d := by
  obtain ⟨w, l, r⟩ := common h
  obtain ⟨_, _, rfl, ac, bd⟩ := piMany l rfl
  obtain ⟨_, _, eq, cf, dg⟩ := piMany r rfl
  cases eq
  exact ⟨.trans (ofMany ac) (.sym (ofMany cf)), .trans (ofMany bd) (.sym (ofMany dg))⟩

end ComputationalEq
end CCGo.Source
