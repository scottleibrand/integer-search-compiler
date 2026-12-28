import Std

namespace Configuration

-- One bit per labelled feature. The head of a list is feature zero.
def assignments : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (assignments n).map (false :: ·) ++ (assignments n).map (true :: ·)

def models (n : Nat) (p : List Bool → Bool) : Nat :=
  ((assignments n).filter p).length

theorem transfer (n : Nat) (p q : List Bool → Bool) (h : ∀ xs, p xs = q xs) :
    models n p = models n q := by rw [funext h]

theorem split (n : Nat) (p : List Bool → Bool) :
    models (n+1) p = models n (fun xs => p (false :: xs)) +
                      models n (fun xs => p (true :: xs)) := by
  simp [models, assignments, List.filter_map, Function.comp_def]

theorem forced (n : Nat) (p : List Bool → Bool) (b : Bool)
    (h : ∀ xs, p ((!b) :: xs) = false) :
    models (n+1) p = models n (fun xs => p (b :: xs)) := by
  rw [split]
  cases b <;> simp at h <;> simp [models, h]

theorem unused (n : Nat) (p : List Bool → Bool)
    (h : ∀ xs, p (false :: xs) = p (true :: xs)) :
    models (n+1) p = 2 * models n (fun xs => p (true :: xs)) := by
  rw [split, transfer n _ _ h, Nat.two_mul]

-- Multiplication is valid when each predicate reads only its own block.
theorem independent {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    ((xs.flatMap fun x => ys.map fun y => (x,y)).filter
      (fun z => p z.1 && q z.2)).length =
    (xs.filter p).length * (ys.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;>
      simp [List.filter_map, Function.comp_def, h, ih, Nat.add_mul, Nat.add_comm]

end Configuration
