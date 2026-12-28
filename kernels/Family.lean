import Std

/- The logical core of dependency-based reuse and bounded history.
   No assumptions about the shape of a particular timetable. -/
namespace Family

/-- A pure terminating decision, with the next address depending on past reads. -/
inductive Query (α : Type) where
  | done (answer : α)
  | ask (address : Nat) (next : Nat → Query α)

variable {α : Type}

def run (a : Nat → Nat) : Query α → α
  | .done v => v
  | .ask k next => run a (next (a k))

def covered (a : Nat → Nat) (reads : Nat → Prop) : Query α → Prop
  | .done _ => True
  | .ask k next => reads k ∧ covered a reads (next (a k))

/-- It even suffices to agree on an overestimate of the old trace alone. -/
theorem reuse (a b : Nat → Nat) (reads : Nat → Prop)
    (same : ∀ k, reads k → a k = b k) (q : Query α)
    (h : covered a reads q) : run a q = run b q := by
  induction q with
  | done v => rfl
  | ask k next ih =>
    simp only [covered] at h
    rw [run, run, ← same k h.1]
    exact ih (a k) h.2

/-- A live row and the new destination cannot alias. -/
theorem distinct {d t r : Nat} (lt : r < t) (recent : t - r < d) :
    r % d ≠ t % d := by
  intro eq
  have hr := Nat.mod_add_div r d
  have ht := Nat.mod_add_div t d
  by_cases le : t / d ≤ r / d
  · have h := Nat.mul_le_mul_left d le
    omega
  · have h := Nat.mul_le_mul_left d (show r / d + 1 ≤ t / d by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega

/-- Each α is an entire row. A reader takes the original logical row number. -/
def ring (d : Nat) (step : Nat → (Nat → α) → α) (init : Nat → α) :
    Nat → Nat → α
  | 0 => init
  | t+1 =>
    let prev := ring d step init t
    fun j => if j = t % d then step t (fun r => prev (r % d)) else prev j

theorem retained (d : Nat) (step : Nat → (Nat → α) → α) (init full : Nat → α)
    (depends : ∀ t f, (∀ r, r < t → t - r < d → f r = full r) → step t f = full t)
    (n : Nat) : ∀ r, r < n → n - r ≤ d →
      ring d step init n (r % d) = full r := by
  induction n with
  | zero => intro r h; omega
  | succ t ih =>
    intro r lt recent
    rw [ring]
    by_cases eq : r = t
    · subst r
      simp only [ite_true]
      apply depends
      intro k h h'
      exact ih k h (by omega)
    · have sep := distinct (t := t) (r := r) (d := d) (by omega) (by omega)
      simp only [ite_eq_right sep]
      exact ih r (by omega) (by omega)

/-- The unsigned charge update stays representable throughout the family. -/
theorem charge_word {t skip take price : Nat} (time : t < 349)
    (hs : skip ≤ t * (4294967295 / 349)) (ht : take ≤ t * (4294967295 / 349))
    (hp : price ≤ 4294967295 / 349) :
    max skip (take + price) ≤ (t+1) * (4294967295 / 349) ∧
    (t+1) * (4294967295 / 349) ≤ 4294967295 := by
  omega

#print axioms reuse
#print axioms distinct
#print axioms retained
#print axioms charge_word
end Family
