import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Projection

theorem floor_mod (x d m : ℤ) (hd : 0 < d) (hm : 0 < m) :
    x % (d*m) / d = x / d % m := by
  have pos := mul_pos hd hm
  have hn := Int.emod_nonneg x pos.ne'
  have ht := Int.emod_lt_of_pos x pos
  have uq := Int.emod_eq_of_lt (Int.ediv_nonneg hn hd.le)
    ((Int.ediv_lt_iff_lt_mul hd).mpr (by rw [mul_comm m d]; exact ht))
  conv_rhs => lhs; lhs; rw [← Int.emod_add_mul_ediv x (d*m)]
  rw [mul_assoc, Int.add_mul_ediv_left _ _ hd.ne', Int.add_mul_emod_self_left, uq]

inductive Expr
| arg (i : ℕ)
| lit (n : ℤ)
| plus (a b : Expr)
| minus (a b : Expr)
| times (a b : Expr)
| power (a : Expr) (e : ℕ)
| floor (a : Expr) (d : ℤ) (hd : 0 < d)
| rem (a : Expr) (d : ℤ) (hd : 0 < d)

variable (input : ℕ → ℤ)
def value : Expr → ℤ
| .arg i => input i
| .lit n => n
| .plus a b => value a + value b
| .minus a b => value a - value b
| .times a b => value a * value b
| .power a e => value a ^ e
| .floor a d _ => value a / d
| .rem a d _ => value a % d

def project : Expr → ℤ → ℤ
| .arg i,m => input i % m
| .lit n,m => n % m
| .plus a b,m => (project a m + project b m) % m
| .minus a b,m => (project a m - project b m) % m
| .times a b,m => (project a m * project b m) % m
| .power a e,m => (project a m ^ e) % m
| .floor a d _,m => project a (d*m) / d
| .rem a d _,m => project a d % m

theorem correct (e : Expr) (m : ℤ) (hm : 0 < m) :
    project input e m = value input e % m := by
  induction e generalizing m with
  | arg | lit => rfl
  | plus a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.add_emod]
  | minus a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.sub_emod]
  | times a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.mul_emod]
  | power a k ha =>
    rw [project, value, ha m hm]
    exact (show value input a % m ≡ value input a [ZMOD m] from Int.emod_emod ..).pow k
  | floor a d hd ha => rw [project, value, ha _ (mul_pos hd hm), floor_mod _ _ _ hd hm]
  | rem a d hd ha => rw [project, value, ha _ hd]

def capped (p k : ℕ) (x : ℤ) := if x = 0 then k else min k (padicValInt p x)
variable {p : ℕ} [Fact p.Prime]
theorem le_cap (k i : ℕ) (x : ℤ) :
    i ≤ capped p k x ↔ i ≤ k ∧ (p:ℤ)^i ∣ x := by
  rw [padicValInt_dvd_iff]
  unfold capped
  split <;> simp_all

theorem cap_residue (k : ℕ) (x y : ℤ) (h : x ≡ y [ZMOD (p:ℤ)^k]) :
    capped p k x = capped p k y := by
  suffices ∀ i, i ≤ capped p k x ↔ i ≤ capped p k y from
    le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
  intro i
  rw [le_cap, le_cap]
  by_cases l : i ≤ k
  · rw [(h.of_dvd (pow_dvd_pow (p:ℤ) l)).dvd_iff]
  · simp [l]

theorem cap_times (k : ℕ) (x y : ℤ) :
    capped p k (x*y) = min k (capped p k x + capped p k y) := by
  by_cases hx : x=0
  · simp [hx,capped]
  by_cases hy : y=0
  · simp [hy,capped]
  simp only [capped, ite_eq_right hx, ite_eq_right hy, ite_eq_right (mul_ne_zero hx hy),padicValInt.mul hx hy]
  omega

theorem cap_power (k e : ℕ) (x : ℤ) :
    capped p k (x^e) = min k (e * capped p k x) := by
  induction e with
  | zero => simp [capped]
  | succ e ih =>
    rw [pow_succ, cap_times, ih, Nat.succ_mul]
    omega
#print axioms correct
#print axioms cap_residue
#print axioms cap_times
#print axioms cap_power
end Projection
