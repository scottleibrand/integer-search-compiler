import Products

/-! A strict likelihood-ratio threshold where the log1p shortcut loses a count.
All integer exponents below refer to the original comparison after multiplying
both binomial likelihoods by the same positive constant. -/
namespace Likelihood
open Products

def digits (n : ℕ) : List Bool := (List.range 30).map (fun i => n.testBit i)
def nullSide : Side := [[(500, digits 832498445)]]
def alternative (k : ℕ) : Side := [[(499, digits (832498445-k)), (501, digits k)]]

theorem single (x n : ℕ) (h : exponent (digits n) = n) :
    total [[(x, digits n)]] = x^n := by
  simp only [total, value, h, Nat.add_zero, Nat.mul_one]

theorem null_value : total nullSide = 500^832498445 :=
  single 500 832498445 (by decide +kernel)

theorem alt_value (k : ℕ) (hk : exponent (digits k) = k)
    (hr : exponent (digits (832498445-k)) = 832498445-k) :
    total (alternative k) = 501^k * 499^(832498445-k) := by
  simp only [alternative, total, value, hk, hr, Nat.add_zero, Nat.mul_one]
  exact Nat.mul_comm _ _

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem below : 501^416665471 * 499^(832498445-416665471) < 500^832498445 := by
  rw [← null_value, ← alt_value 416665471 (by decide +kernel) (by decide +kernel)]
  apply separated 80 7464001396
  decide +kernel

theorem above : 500^832498445 < 501^416665472 * 499^(832498445-416665472) := by
  rw [← null_value, ← alt_value 416665472 (by decide +kernel) (by decide +kernel)]
  apply separated 80 7464001396
  decide +kernel

theorem step (n i : ℕ) (hi : i < n) :
    501^i * 499^(n-i) ≤ 501^(i+1) * 499^(n-(i+1)) := by
  rw [show n-i = (n-(i+1))+1 by omega, pow_succ, pow_succ, ← Nat.mul_assoc]
  rw [Nat.mul_right_comm (501^i) 501]
  exact Nat.mul_le_mul_left _ (by decide)

theorem cutoff (k : ℕ) (hk : k ≤ 832498445) :
    500^832498445 < 501^k * 499^(832498445-k) ↔ 416665472 ≤ k := by
  apply threshold (fun i => 500^832498445 < 501^i * 499^(832498445-i))
    832498445 416665472 (by decide) _ _ _ k hk
  · intro i hi h
    exact lt_of_lt_of_le h (step _ _ hi)
  · intro _
    rw [show 416665472 - 1 = (416665471 : ℕ) by decide]
    exact Nat.not_lt.mpr (Nat.le_of_lt below)
  · intro _
    exact above

#print axioms cutoff
end Likelihood
