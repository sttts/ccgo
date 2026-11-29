namespace CCGo.Source

-- The free variables are X. Under a binder, none is the new variable and
-- some x denotes the previously free x. Sort 0 is Prop, Sort (i+1) is Type(i).
inductive Term : Type → Type 1 where
  | var : X → Term X
  | sort : Nat → Term X
  | pi : Term X → Term (Option X) → Term X
  | lam : Term X → Term (Option X) → Term X
  | app : Term X → Term X → Term X
  | letE : Term X → Term X → Term (Option X) → Term X

namespace Term

def extend (x : α) (f : X → α) : Option X → α
  | none => x
  | some y => f y

def ren (t : Term X) (r : X → Y) : Term Y :=
  match t with
  | .var x => .var (r x)
  | .sort i => .sort i
  | .pi a b => .pi (a.ren r) (b.ren (Option.map r))
  | .lam a b => .lam (a.ren r) (b.ren (Option.map r))
  | .app f x => .app (f.ren r) (x.ren r)
  | .letE a x b => .letE (a.ren r) (x.ren r) (b.ren (Option.map r))

def liftSub (s : X → Term Y) : Option X → Term (Option Y) :=
  extend (.var none) (fun x => (s x).ren some)

def sub (t : Term X) (s : X → Term Y) : Term Y :=
  match t with
  | .var x => s x
  | .sort i => .sort i
  | .pi a b => .pi (a.sub s) (b.sub (liftSub s))
  | .lam a b => .lam (a.sub s) (b.sub (liftSub s))
  | .app f x => .app (f.sub s) (x.sub s)
  | .letE a x b => .letE (a.sub s) (x.sub s) (b.sub (liftSub s))

def inst (body : Term (Option X)) (x : Term X) := body.sub (extend x .var)

end Term

abbrev Ctx (X : Type) := X → Term X

def bind (Γ : Ctx X) (a : Term X) : Ctx (Option X) :=
  Term.extend (a.ren some) (fun x => (Γ x).ren some)

def nil : Ctx Empty := Empty.elim
def churchFalse : Term Empty := .pi (.sort 0) (.var none)

-- An impredicative result in Prop; otherwise take the larger sort.
def piLevel (i j : Nat) := if j = 0 then 0 else max i j

mutual
  inductive Typing : {X : Type} → Ctx X → Term X → Term X → Prop where
    | var (x : X) : Typing Γ (.var x) (Γ x)
    | sort (i : Nat) : Typing Γ (.sort i) (.sort (i+1))
    | pi : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) →
        Typing Γ (.pi a b) (.sort (piLevel i j))
    | lam : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) →
        Typing (bind Γ a) t b → Typing Γ (.lam a t) (.pi a b)
    | app : Typing Γ f (.pi a b) → Typing Γ x a → Typing Γ (.app f x) (b.inst x)
    | letE : Typing Γ a (.sort i) → Typing Γ x a → Typing (bind Γ a) t b →
        Typing Γ (.letE a x t) (b.inst x)
    | conv : Typing Γ t a → Equal Γ a b (.sort i) → Typing Γ t b

  inductive Equal : {X : Type} → Ctx X → Term X → Term X → Term X → Prop where
    | refl : Typing Γ t a → Equal Γ t t a
    | sym : Equal Γ t u a → Equal Γ u t a
    | trans : Equal Γ t u a → Equal Γ u v a → Equal Γ t v a
    | conv : Equal Γ t u a → Equal Γ a b (.sort i) → Equal Γ t u b
    | beta : Typing Γ a (.sort i) → Typing (bind Γ a) t b → Typing Γ x a →
        Equal Γ (.app (.lam a t) x) (t.inst x) (b.inst x)
    | zeta : Typing Γ a (.sort i) → Typing Γ x a → Typing (bind Γ a) t b →
        Equal Γ (.letE a x t) (t.inst x) (b.inst x)
    | pi : Equal Γ a a' (.sort i) → Equal (bind Γ a) b b' (.sort j) →
        Equal Γ (.pi a b) (.pi a' b') (.sort (piLevel i j))
    | lam : Equal Γ a a' (.sort i) → Typing (bind Γ a) b (.sort j) →
        Equal (bind Γ a) t t' b → Equal Γ (.lam a t) (.lam a' t') (.pi a b)
    | app : Equal Γ f f' (.pi a b) → Equal Γ x x' a → Equal Γ (.app f x) (.app f' x') (b.inst x)
    | letE : Equal Γ a a' (.sort i) → Equal Γ x x' a → Equal (bind Γ a) t t' b →
        Equal Γ (.letE a x t) (.letE a' x' t') (b.inst x)
    | proof : Typing Γ p (.sort 0) → Typing Γ t p → Typing Γ u p → Equal Γ t u p
end

end CCGo.Source
