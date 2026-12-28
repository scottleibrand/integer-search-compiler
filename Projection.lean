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

/-- Signed masks use the low n bits of the Euclidean residue, including
    for negative operands. The frontend chooses n with b < 2^n. -/
def mask (x : ℤ) (n b : ℕ) : ℤ := (x % (2:ℤ)^n).toNat &&& b

inductive Expr
| arg (i : ℕ)
| absolute (a : Expr)
| bits (a : Expr) (n b : ℕ)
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
| .absolute a => |value a|
| .bits a n b => mask (value a) n b
| .lit n => n
| .plus a b => value a + value b
| .minus a b => value a - value b
| .times a b => value a * value b
| .power a e => value a ^ e
| .floor a d _ => value a / d
| .rem a d _ => value a % d

def project : Expr → ℤ → ℤ
| .arg i,m => input i % m
| .absolute a,m => |project a 0| % m
| .bits a n b,m => mask (project a ((2:ℤ)^n)) n b % m
| .lit n,m => n % m
| .plus a b,m => (project a m + project b m) % m
| .minus a b,m => (project a m - project b m) % m
| .times a b,m => (project a m * project b m) % m
| .power a e,m => (project a m ^ e) % m
| .floor a d _,m => project a (d*m) / d
| .rem a d _,m => project a d % m

theorem correct (e : Expr) (m : ℤ) (hm : 0 ≤ m) :
    project input e m = value input e % m := by
  induction e generalizing m with
  | arg | lit => rfl
  | absolute a h => simp only [project,value,h 0 le_rfl,Int.emod_zero]
  | bits a n b h => simp only [project,value,h _ (pow_nonneg (by decide : (0:ℤ) ≤ 2) n),mask,Int.emod_emod]
  | plus a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.add_emod]
  | minus a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.sub_emod]
  | times a b ha hb => rw [project, value, ha m hm, hb m hm, ← Int.mul_emod]
  | power a k ha =>
    rw [project, value, ha m hm]
    exact (show value input a % m ≡ value input a [ZMOD m] from Int.emod_emod ..).pow k
  | floor a d hd ha =>
    rw [project, value, ha _ (mul_nonneg hd.le hm)]
    rcases hm.eq_or_lt with eq|lt
    · subst m; simp
    · exact floor_mod _ _ _ hd lt
  | rem a d hd ha => rw [project, value, ha _ hd.le]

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

namespace Projection

/-- A zero modulus requests an exact value. An aggregate LCM suffices for
    every divisor requested by a leaf of the expression. -/
def needs (modes : ℕ → ℤ) : Expr → ℤ → Bool
  | .arg i,m => decide (m ∣ modes i)
  | .lit _,_ => true
  | .plus a b,m | .minus a b,m | .times a b,m => needs modes a m && needs modes b m
  | .absolute a,_ => needs modes a 0
  | .bits a n b,_ => decide (b < 2^n) && needs modes a ((2:ℤ)^n)
  | .power a _,m => needs modes a m
  | .floor a d _,m => needs modes a (d*m)
  | .rem a d _,_ => needs modes a d

def loaded (input modes : ℕ → ℤ) (i : ℕ) := input i % modes i

theorem stable (input modes : ℕ → ℤ) (e : Expr) (m : ℤ) (ok : needs modes e m = true) :
    project (loaded input modes) e m = project input e m := by
  induction e generalizing m with
  | arg i =>
    simp only [needs,decide_eq_true_eq] at ok
    exact Int.emod_emod_of_dvd _ ok
  | lit => rfl
  | plus a b ha hb | minus a b ha hb | times a b ha hb =>
    simp only [needs,Bool.and_eq_true] at ok
    simp only [project,ha m ok.1,hb m ok.2]
  | absolute a h => rw [project,project,h 0 ok]
  | bits a n b h => rw [project,project,h _ (Bool.and_eq_true _ _ |>.mp ok).2]
  | floor a d hd h | rem a d hd h => rw [project,project,h _ ok]
  | power a e h => rw [project,project,h _ ok]

theorem certified (input modes : ℕ → ℤ) (e : Expr) (m : ℤ) (hm : 0 ≤ m)
    (ok : needs modes e m = true) :
    project (loaded input modes) e m = value input e % m := by
  rw [stable input modes e m ok, correct input e m hm]

def vpNeeds (modes : ℕ → ℤ) (p k : ℕ) : Expr → Bool
  | .arg _ | .lit _ => true
  | .times a b => vpNeeds modes p k a && vpNeeds modes p k b
  | .power a _ => vpNeeds modes p k a
  | e => needs modes e ((p:ℤ)^k)

def direct (input modes : ℕ → ℤ) (p k : ℕ) : Expr → ℕ
  | .arg i => capped p k (input i)
  | .lit z => capped p k z
  | .times a b => min k (direct input modes p k a + direct input modes p k b)
  | .power a n => min k (n * direct input modes p k a)
  | e => capped p k (project (loaded input modes) e ((p:ℤ)^k))

theorem vp_correct (input modes : ℕ → ℤ) (p k : ℕ) [Fact p.Prime] (e : Expr)
    (ok : vpNeeds modes p k e = true) :
    direct input modes p k e = capped p k (value input e) := by
  have fallback (e : Expr) (h : needs modes e ((p:ℤ)^k) = true) :
      capped p k (project (loaded input modes) e ((p:ℤ)^k)) = capped p k (value input e) := by
    rw [certified input modes e _ (pow_nonneg (Int.natCast_nonneg _) k) h]
    apply cap_residue
    exact Int.emod_emod ..
  induction e with
  | arg | lit => rfl
  | times a b ha hb =>
    simp only [vpNeeds,Bool.and_eq_true] at ok
    rw [direct,value,ha ok.1,hb ok.2,cap_times]
  | power a e ha => rw [direct,value,ha ok,cap_power]
  | _ => exact fallback _ ok

#print axioms certified
#print axioms vp_correct
end Projection
