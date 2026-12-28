import Std

namespace Placement

/- Each pair gives a host's resident weight and whether it is retired.
   The forced weight is additional, so no resident may also be counted there.
   An application must justify the resident and forced weights it supplies. -/

def retiredWeight (hs : List (Nat × Bool)) : Nat :=
  (hs.map fun h => if h.2 then h.1 else 0).sum

/-- Nat subtraction supplies max(t - w, 0). -/
def deficit (weights : List Nat) (t : Nat) : Nat :=
  (weights.map fun w => t - w).sum

/-- Every retired host contributes at least t after adding its deficit.
Adding the deficits of retained hosts only increases that upper side. -/
theorem retirement_bound (hs : List (Nat × Bool)) (k forced actual t : Nat)
    (hk : hs.countP Prod.snd = k) (ha : forced + retiredWeight hs ≤ actual) :
    forced + k*t ≤ actual + deficit (hs.map Prod.fst) t := by
  have aux : hs.countP Prod.snd * t ≤ retiredWeight hs + deficit (hs.map Prod.fst) t := by
    clear hk ha
    induction hs with
    | nil => simp [retiredWeight, deficit]
    | cons h hs ih =>
      rcases h with ⟨w, flag⟩
      cases flag <;> simp [retiredWeight, deficit, Nat.add_mul] at ih ⊢ <;> omega
  rw [hk] at aux
  omega

/-- One threshold certifies a lower bound without trusting a sort. -/
def lowerBound (weights : List Nat) (k forced t : Nat) : Nat :=
  forced + (k*t - deficit weights t)

theorem lowerBound_le (hs : List (Nat × Bool)) (k forced actual t : Nat)
    (hk : hs.countP Prod.snd = k) (ha : forced + retiredWeight hs ≤ actual) :
    lowerBound (hs.map Prod.fst) k forced t ≤ actual := by
  have := retirement_bound hs k forced actual t hk ha
  unfold lowerBound
  omega

/-- A necessary condition on the selection of hosts alone. -/
def CanRetire (weights : List Nat) (k forced budget : Nat) : Prop :=
  ∃ hs : List (Nat × Bool), hs.map Prod.fst = weights ∧ hs.countP Prod.snd = k ∧
    forced + retiredWeight hs ≤ budget

theorem retirement_impossible (weights : List Nat) (k forced budget t : Nat)
    (h : budget < lowerBound weights k forced t) :
    ¬ CanRetire weights k forced budget := by
  rintro ⟨hs, rfl, hk, ha⟩
  exact Nat.not_lt_of_ge (lowerBound_le hs k forced budget t hk ha) h

-- The two cheapest hosts cost 2 + 4. Three forced moves bring the minimum to 9.
example : ¬ CanRetire [9, 2, 13, 4] 2 3 8 :=
  retirement_impossible [9, 2, 13, 4] 2 3 8 4 (by decide +kernel)

example : CanRetire [9, 2, 13, 4] 2 3 9 :=
  ⟨[(9, false), (2, true), (13, false), (4, true)], by decide +kernel⟩

#print axioms retirement_bound
#print axioms lowerBound_le
#print axioms retirement_impossible
end Placement
