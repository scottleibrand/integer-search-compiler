import Std

/- Guarded composition and independent proposal checking.
   A decline carries no value. Fallback policy is external. -/
namespace Bridge

structure Step (A B R : Type) (src : A → R) (dst : B → R) where
  run : A → Option B
  sound : ∀ a b, run a = some b → dst b = src a

variable {A B C R : Type} {f : A → R} {g : B → R} {h : C → R}

def chain (p : Step A B R f g) (q : Step B C R g h) : Step A C R f h where
  run a := (p.run a).bind q.run
  sound := by
    intro a c ha
    cases e : p.run a with
    | none => simp [e] at ha
    | some b =>
      simp only [e, Option.bind_some] at ha
      exact (q.sound b c ha).trans (p.sound a b e)

theorem fallback (p : Step A R R f id) (a : A) :
    (p.run a).getD (f a) = f a := by
  cases e : p.run a with
  | none => rfl
  | some r => exact p.sound a r e

-- Scalar first-index search, half-open domain, stop denotes no hit.
-- The predicate may already include negation or a strict comparison.
def Cuts (hit : Nat → Bool) (stop k : Nat) : Prop :=
  k ≤ stop ∧ ∀ i, i < stop → (hit i = true ↔ k ≤ i)

def accepts (hit : Nat → Bool) (stop k : Nat) : Bool :=
  decide (k ≤ stop) && (k == stop || hit k) && (k == 0 || !hit (k-1))

theorem unique {hit : Nat → Bool} {stop a b : Nat}
    (x : Cuts hit stop a) (y : Cuts hit stop b) : a = b := by
  obtain ⟨xa, xb⟩ := x
  obtain ⟨ya, yb⟩ := y
  by_cases e : a < b
  · have := (yb a (by omega)).mp ((xb a (by omega)).mpr (by omega))
    omega
  by_cases d : b < a
  · have := (xb b (by omega)).mp ((yb b (by omega)).mpr (by omega))
    omega
  omega

-- The source theorem "Cuts hit stop expected" includes monotonicity and
-- defines the intended answer. The proposer can return any natural number.
theorem checked {hit : Nat → Bool} {stop expected k : Nat}
    (spec : Cuts hit stop expected) (ok : accepts hit stop k = true) :
    k = expected := by
  obtain ⟨bound, iffHit⟩ := spec
  simp only [accepts, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨limit, atK⟩, prev⟩ := ok
  have lo : expected ≤ k := by
    cases atK with
    | inl e => omega
    | inr t =>
      by_cases lt : k < stop
      · exact (iffHit k lt).mp t
      · omega
  by_cases e : expected < k
  · have t := (iffHit (k-1) (by omega)).mpr (by omega)
    simp [t] at prev
    omega
  omega

-- A native answer is data. Neither source evaluation nor proposer code is
-- needed in the fast path when the two hit evaluations are independent.
def checkedStep {f' : A → Nat} (hit : A → Nat → Bool) (stop : A → Nat)
    (spec : ∀ a, Cuts (hit a) (stop a) (f' a))
    (propose : A → Option Nat) : Step A Nat Nat f' id where
  run a := (propose a).filter (accepts (hit a) (stop a))
  sound := by
    intro a k ok
    exact checked (spec a) (Option.filter_eq_some_iff.mp ok).2

example : accepts (fun i => decide (3 ≤ i)) 5 3 = true := by decide
example : accepts (fun i => decide (3 ≤ i)) 5 4 = false := by decide
example : accepts (fun _ => false) 5 5 = true := by decide
example : accepts (fun _ => true) 0 0 = true := by decide
-- Omitting the cut hypothesis is unsound. Index 0 was already a hit.
example : accepts (fun i => decide (i = 0 ∨ i = 3)) 5 3 = true := by decide

#print axioms chain
#print axioms fallback
#print axioms checked
#print axioms checkedStep
end Bridge
