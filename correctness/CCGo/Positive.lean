import CCGo.Inductive

namespace CCGo.Inductive

universe u

-- A strictly positive payload expression. The domain of a function field is
-- chosen before its recursive results. Sigma chooses subsequent fields from
-- earlier nonrecursive data. A recursive occurrence has a fixed result index.
inductive Payload (I : Type u) : Type (u+1) where
  | field (A : Type u)
  | child (i : I)
  | sigma (A : Type u) (rest : A → Payload I)
  | pi (A : Type u) (rest : A → Payload I)

namespace Payload

-- Substitute strictly positive expressions for the recursive occurrences.
def bind (d : Payload I) (f : I → Payload J) : Payload J :=
  match d with
  | .field A => .field A
  | .child i => f i
  | .sigma A b => .sigma A (fun a => (b a).bind f)
  | .pi A b => .pi A (fun a => (b a).bind f)

-- Split a payload into its stored nonrecursive shape and recursive positions.
def Shape : Payload I → Type u
  | .field A => A
  | .child _ => PUnit
  | .sigma _ b => (a : _) × (b a).Shape
  | .pi A b => (a : A) → (b a).Shape

def Position : (d : Payload I) → d.Shape → Type u
  | .field _, _ => PEmpty
  | .child _, _ => PUnit
  | .sigma _ b, ⟨a, s⟩ => (b a).Position s
  | .pi A b, s => (a : A) × (b a).Position (s a)

def index : (d : Payload I) → (s : d.Shape) → d.Position s → I
  | .field _, _, j => nomatch j
  | .child i, _, _ => i
  | .sigma _ b, ⟨a, s⟩, j => (b a).index s j
  | .pi _ b, s, ⟨a, j⟩ => (b a).index (s a) j

-- Interpret fields with an arbitrary recursive family X. Unpacking rebuilds
-- the original payload type, even when a field is itself an entire record.
def Meaning (X : I → Type u) : Payload I → Type u
  | .field A => A
  | .child i => X i
  | .sigma _ b => (a : _) × (b a).Meaning X
  | .pi A b => (a : A) → (b a).Meaning X

def unpack {X : I → Type u} : (d : Payload I) → (s : d.Shape) →
    ((j : d.Position s) → X (d.index s j)) → d.Meaning X
  | .field _, a, _ => a
  | .child _, _, kids => kids .unit
  | .sigma _ b, ⟨a, s⟩, kids => ⟨a, (b a).unpack s kids⟩
  | .pi _ b, s, kids => fun a => (b a).unpack (s a) (fun j => kids ⟨a, j⟩)

def pack {X : I → Type u} : (d : Payload I) → d.Meaning X →
    (s : d.Shape) × ((j : d.Position s) → X (d.index s j))
  | .field _, a => ⟨a, fun j => nomatch j⟩
  | .child _, x => ⟨.unit, fun _ => x⟩
  | .sigma _ b, ⟨a, rest⟩ =>
    let fields := (b a).pack rest
    ⟨⟨a, fields.1⟩, fields.2⟩
  | .pi _ b, f =>
    let fields := fun a => (b a).pack (f a)
    ⟨fun a => (fields a).1, fun ⟨a, j⟩ => (fields a).2 j⟩

-- Compare function fields pointwise, so the round trip needs no axiom of
-- function extensionality. Dependent tails are compared at the same index.
def Agrees {X : I → Type u} : (d : Payload I) → d.Meaning X → d.Meaning X → Prop
  | .field _, x, y => x = y
  | .child _, x, y => x = y
  | .pi _ b, f, g => ∀ a, (b a).Agrees (f a) (g a)
  | .sigma _ b, ⟨a, x⟩, ⟨a', y⟩ => ∃ e : a = a', (b a').Agrees (e ▸ x) y

theorem roundTrip {X : I → Type u} (d : Payload I) (x : d.Meaning X) :
    let fields := d.pack x
    d.Agrees (d.unpack fields.1 fields.2) x := by
  induction d with
  | field | child => exact rfl
  | pi _ _ ih => exact fun a => ih a (x a)
  | sigma _ _ ih =>
    obtain ⟨a, tail⟩ := x
    exact ⟨rfl, ih a tail⟩

def signature {I : Type u} (Tag : Type u) (fields : Tag → Payload I)
    (result : (c : Tag) → (fields c).Shape → I) : Signature I where
  Tag := Tag
  Payload := fun c => (fields c).Shape
  result := result
  Child := fun c => (fields c).Position
  childIndex := fun c => (fields c).index

end Payload
end CCGo.Inductive
