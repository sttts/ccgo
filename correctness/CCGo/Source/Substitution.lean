import CCGo.Source.Syntax

namespace CCGo.Source
namespace Term

-- Pointwise premises avoid quotienting syntax or assuming function extensionality.
theorem renRen (t : Term X) (r : X → Y) (s : Y → Z) (u : X → Z)
    (h : ∀ x, s (r x) = u x) : (t.ren r).ren s = t.ren u := by
  induction t generalizing Y Z with
  | var x => exact congrArg var (h x)
  | sort => rfl
  | _ =>
    simp only [ren]
    congr 1 <;> first
      | apply_assumption <;> exact h
      | apply_assumption <;> exact Option.rec rfl (fun x => congrArg some (h x))

theorem renSub (t : Term X) (r : X → Y) (s : Y → Term Z) (u : X → Term Z)
    (h : ∀ x, s (r x) = u x) : (t.ren r).sub s = t.sub u := by
  induction t generalizing Y Z with
  | var x => exact h x
  | sort => rfl
  | _ =>
    simp only [ren, sub]
    congr 1 <;> first
      | apply_assumption <;> exact h
      | apply_assumption <;> exact Option.rec rfl (fun x => congrArg (·.ren some) (h x))

theorem subRen (t : Term X) (r : X → Term Y) (s : Y → Z) (u : X → Term Z)
    (h : ∀ x, (r x).ren s = u x) : (t.sub r).ren s = t.sub u := by
  have lift {X Y Z : Type} {r : X → Term Y} {s : Y → Z} {u : X → Term Z}
      (h : ∀ x, (r x).ren s = u x) (i : Option X) :
      (liftSub r i).ren (Option.map s) = liftSub u i := by
    cases i with
    | none => rfl
    | some x =>
      change ((r x).ren some).ren (Option.map s) = (u x).ren some
      rw [← h x]
      exact ((r x).renRen some (Option.map s) (fun i => some (s i)) (fun _ => rfl)).trans
        ((r x).renRen _ _ _ (fun _ => rfl)).symm
  induction t generalizing Y Z with
  | var x => exact h x
  | sort => rfl
  | _ =>
    simp only [ren, sub]
    congr 1 <;> first | apply_assumption <;> exact h | apply_assumption <;> exact lift h

theorem subSub (t : Term X) (r : X → Term Y) (s : Y → Term Z) (u : X → Term Z)
    (h : ∀ x, (r x).sub s = u x) : (t.sub r).sub s = t.sub u := by
  have lift {X Y Z : Type} {r : X → Term Y} {s : Y → Term Z} {u : X → Term Z}
      (h : ∀ x, (r x).sub s = u x) (i : Option X) :
      (liftSub r i).sub (liftSub s) = liftSub u i := by
    cases i with
    | none => rfl
    | some x =>
      change ((r x).ren some).sub (liftSub s) = (u x).ren some
      rw [← h x]
      exact ((r x).renSub _ _ (fun i => (s i).ren some) (fun _ => rfl)).trans
        ((r x).subRen _ _ _ (fun _ => rfl)).symm
  induction t generalizing Y Z with
  | var x => exact h x
  | sort => rfl
  | _ =>
    simp only [sub]
    congr 1 <;> first | apply_assumption <;> exact h | apply_assumption <;> exact lift h

theorem subVar (t : Term X) (s : X → Term X) (h : ∀ x, s x = .var x) : t.sub s = t := by
  induction t with
  | var x => exact h x
  | sort => rfl
  | _ =>
    simp only [sub]
    congr 1 <;> first | apply_assumption <;> exact h
                      | apply_assumption <;> exact Option.rec rfl (fun x => congrArg (·.ren some) (h x))

theorem instRen (t : Term (Option X)) (x : Term X) (r : X → Y) :
    (t.inst x).ren r = (t.ren (Option.map r)).inst (x.ren r) :=
  (t.subRen _ _ (extend (x.ren r) (fun i => .var (r i))) (Option.rec rfl (fun _ => rfl))).trans
    (t.renSub _ _ _ (Option.rec rfl (fun _ => rfl))).symm

theorem instSub (t : Term (Option X)) (x : Term X) (s : X → Term Y) :
    (t.inst x).sub s = (t.sub (liftSub s)).inst (x.sub s) := by
  apply (t.subSub _ _ (extend (x.sub s) s) (Option.rec rfl (fun _ => rfl))).trans
  apply Eq.symm
  apply t.subSub
  intro i
  cases i with
  | none => rfl
  | some i =>
    exact ((s i).renSub some _ .var (fun _ => rfl)).trans ((s i).subVar _ (fun _ => rfl))

end Term
end CCGo.Source
