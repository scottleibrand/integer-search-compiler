-- Memoize a finite prefix of a pure function. Only the fixed domain and
-- builder enter a reusable constant. Larger indices compute on demand.
structure FixedMemo {α : Type} (f : Nat → α) where
  get : Nat → α
  correct : ∀ i, get i = f i

def FixedMemo.make {α : Type} (size : Nat) (f : Nat → α) : FixedMemo f :=
  let slots := (List.range size).map fun i => Thunk.mk fun _ => f i
  { get := fun i => (slots[i]?.getD (Thunk.mk fun _ => f i)).get
    correct := by
      intro i
      simp only [slots, List.getElem?_map]
      by_cases h : i < size
      · rw [List.getElem?_range h]; rfl
      · rw [List.getElem?_eq_none (by simp; omega)]; rfl }
