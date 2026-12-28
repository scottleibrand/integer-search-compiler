import Std

/- Bounds behind the two integer reciprocal reductions. B = 2^52 in the
   generated vector loop. These results are about natural numbers. -/
namespace Reciprocal

variable {x q B inv : Nat}

private theorem trunc (x B : Nat) (b : 0 < B) :
    x / B * B ≤ x ∧ x < (x / B + 1) * B := by
  have e := Nat.mod_add_div x B
  have l := Nat.mod_lt x b
  rw [Nat.mul_comm B] at e
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Rounding up cannot underestimate the quotient. -/
theorem upper_ge (b : 0 < B) (q0 : 0 < q) (up : B ≤ inv*q) :
    x/q ≤ x*inv/B := by
  apply (Nat.le_div_iff_mul_le b).mpr
  apply Nat.le_of_mul_le_mul_right _ q0
  calc
    x / q * B * q = x / q * q * B := by ac_rfl
    _ ≤ x * B := Nat.mul_le_mul_right B (trunc x q q0).1
    _ ≤ x * (inv*q) := Nat.mul_le_mul_left x up
    _ = x * inv * q := by ac_rfl

/-- A guard on the target residue rules out rounding up to the next quotient. -/
theorem upper_lt (b : 0 < B) (up : inv*q ≤ B+q)
    (guard : x%q*B + x*q < q*B) : x*inv/B < x/q+1 := by
  apply (Nat.div_lt_iff_lt_mul b).mpr
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  have split : x * B = x % q * B + q * (x / q) * B := by
    rw [← Nat.add_mul, Nat.mod_add_div]
  calc
    x * inv * q = x * (inv*q) := by ac_rfl
    _ ≤ x * (B+q) := Nat.mul_le_mul_left x up
    _ = q * (x/q) * B + (x%q*B + x*q) := by rw [Nat.mul_add, split]; omega
    _ < q * (x/q) * B + q * B := Nat.add_lt_add_left guard _
    _ = (x/q+1)*B*q := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; ac_rfl

/-- With a floor reciprocal the provisional quotient is exact or one low. -/
theorem lower (b : 0 < B) (q0 : 0 < q) (small : x < B)
    (low : inv*q ≤ B) (high : B ≤ inv*q + q) :
    x*inv/B ≤ x/q ∧ x/q ≤ x*inv/B+1 := by
  have h := trunc (x*inv) B b
  constructor
  · apply (Nat.le_div_iff_mul_le q0).mpr
    apply Nat.le_of_mul_le_mul_right _ b
    calc
      x*inv/B*q*B = x*inv/B*B*q := by ac_rfl
      _ ≤ x*inv*q := Nat.mul_le_mul_right q h.1
      _ = x*(inv*q) := by ac_rfl
      _ ≤ x*B := Nat.mul_le_mul_left x low
  · suffices x/q < x*inv/B+1+1 by omega
    apply (Nat.div_lt_iff_lt_mul q0).mpr
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    calc
      x*B ≤ x*(inv*q+q) := Nat.mul_le_mul_left x high
      _ = (x*inv+x)*q := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
      _ < ((x*inv/B+1)*B+B)*q :=
        Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add h.2 small) q0
      _ = (x*inv/B+1+1)*q*B := by
          rw [show (x*inv/B+1+1)*q*B = (x*inv/B+1+1)*B*q by ac_rfl, Nat.add_mul (_ + 1) 1 B, Nat.one_mul]

/-- Rounding up overshoots by at most one even at a non-target. -/
theorem upper_le (b : 0 < B) (q0 : 0 < q) (small : x < B)
    (up : inv*q ≤ B+q) : x*inv/B ≤ x/q+1 := by
  suffices x*inv/B < x/q+1+1 by omega
  apply (Nat.div_lt_iff_lt_mul b).mpr
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  calc
    x * inv * q = x * (inv*q) := by ac_rfl
    _ ≤ x * (B+q) := Nat.mul_le_mul_left x up
    _ = x * B + x * q := Nat.mul_add _ _ _
    _ < (x/q+1)*q*B + B*q := Nat.add_lt_add
        (Nat.mul_lt_mul_of_pos_right (trunc x q q0).2 b)
        (Nat.mul_lt_mul_of_pos_right small q0)
    _ = (x/q+1+1)*B*q := by
      rw [Nat.add_mul (_ + 1) 1 B, Nat.one_mul, Nat.add_mul _ B q]
      ac_rfl

/-- After dividing by the gcd, one progression of positions per target
    suffices, given a valid inverse. Also covers a residual period of one. -/
theorem root {g a m u d i : Nat} (pos : 0 < g) (inverse : u*a % m = 1 % m) :
    g*a*i % (g*m) = g*d % (g*m) ↔ i % m = u*d % m := by
  rw [Nat.mul_assoc g, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
  have cancel (x : Nat) : u*(a*x) % m = x % m := by
    rw [← Nat.mul_assoc, ← Nat.mod_mul_mod, inverse, Nat.mod_mul_mod, Nat.one_mul]
  constructor
  · intro e
    have h := Nat.eq_of_mul_eq_mul_left pos e
    rw [← cancel i, ← Nat.mul_mod_mod, h, Nat.mul_mod_mod]
  · intro e
    have h : a*i % m = d % m := by
      rw [← Nat.mul_mod_mod, e, Nat.mul_mod_mod,
          show a*(u*d) = u*(a*d) by ac_rfl, cancel]
    rw [h]

theorem no_root {g a m d i : Nat} (bad : d % g ≠ 0) :
    g*a*i % (g*m) ≠ d % (g*m) := by
  intro h
  have e := congrArg (· % g) h
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mul_assoc, Nat.mul_mod_right] at e
  exact bad e.symm

#print axioms root
#print axioms no_root
#print axioms upper_le
#print axioms upper_ge
#print axioms upper_lt
#print axioms lower
end Reciprocal
