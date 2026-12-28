import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic for products.py. The concrete checker starts at the two lists of
positive integer products after taking out a common positive rational factor. -/
namespace Products

theorem collect (x : ℚ) (hx : 0 < x) (i j : ℤ) :
    x ^ i * x ^ j = x ^ (i + j) := (zpow_add₀ hx.ne' i j).symm

theorem nested (x : ℚ) (i j : ℤ) : (x ^ i) ^ j = x ^ (i*j) := (zpow_mul x i j).symm

theorem divide (x y : ℚ) (i : ℤ) : (x / y)^i = x^i * y^(-i) := by
  rw [div_zpow, zpow_neg, div_eq_mul_inv]

theorem distribute (x y : ℚ) (i : ℤ) : (x * y) ^ i = x ^ i * y ^ i :=
  mul_zpow x y i

theorem extract (x : ℚ) (hx : 0 < x) (i j : ℤ) (h : j ≤ i) :
    x ^ i = x ^ j * x ^ (i - j).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr h), ← zpow_add₀ hx.ne']
  ring_nf

theorem remove_common (a b c : ℚ) (hc : 0 < c) :
    (0 < c * a - c * b ↔ b < a) ∧ (c * a - c * b = 0 ↔ a = b) := by
  rw [← mul_sub, mul_pos_iff_of_pos_left hc, sub_pos, mul_eq_zero, sub_eq_zero]
  simp [hc.ne']

theorem choose_eq (n k : ℕ) (hk : k ≤ n) :
    (n.choose k : ℚ) = n.factorial / ((k.factorial : ℚ) * (n-k).factorial) := by
  have hp := Nat.factorial_pos k
  have hq := Nat.factorial_pos (n-k)
  apply (eq_div_iff (by positivity)).mpr
  rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    Nat.choose_mul_factorial_mul_factorial hk]

theorem gap (n k : ℕ) (e : ℤ) :
    ((n+k).factorial : ℚ)^e =
    (n.factorial : ℚ)^e * ((n+1).ascFactorial k : ℚ)^e := by
  rw [← mul_zpow, ← Nat.cast_mul, Nat.factorial_mul_ascFactorial]

/-- If a monotone rounding map agrees on the endpoints, any interior value
rounds the same way. Positive and negative zero need separate encoding checks. -/
theorem stable {α : Type} [PartialOrder α] (round : ℚ → α) (hm : Monotone round)
    {l x h : ℚ} (a : l ≤ x) (b : x ≤ h) (same : round l = round h) :
    round x = round l := le_antisymm ((hm b).trans same.ge) (hm a)

theorem quotient {a b c d x y : ℚ}
    (ha : 0 ≤ a) (hc : 0 < c) (ax : a ≤ x) (xb : x ≤ b) (cy : c ≤ y) (yd : y ≤ d) :
    a / d ≤ x / y ∧ x / y ≤ b / c :=
  ⟨div_le_div₀ (ha.trans ax) ax (hc.trans_le cy) yd,
   div_le_div₀ ((ha.trans ax).trans xb) xb hc cy⟩

/-- Natural number bounds, with a binary scale shared by both endpoints. -/
structure Box where
  l : ℕ
  h : ℕ
  k : ℕ

def Holds (b : Box) (x : ℕ) := b.l * 2^b.k ≤ x ∧ x ≤ b.h * 2^b.k

def exact (x : ℕ) : Box := ⟨x, x, 0⟩
theorem exact_ok (x : ℕ) : Holds (exact x) x := by simp [Holds, exact]

def dropBits (b : Box) (d : ℕ) : Box :=
  ⟨b.l / 2^d, (b.h + 2^d - 1) / 2^d, d + b.k⟩

theorem drop_ok {b : Box} {x : ℕ} (hb : Holds b x) (d : ℕ) :
    Holds (dropBits b d) x := by
  have ceil : b.h ≤ (b.h + 2^d - 1) / 2^d * 2^d := by
    have := Nat.lt_div_mul_add (a := b.h + 2^d - 1) (show 0 < 2^d by positivity)
    omega
  unfold Holds dropBits
  simp only [pow_add, ← Nat.mul_assoc]
  exact ⟨(Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hb.1,
    hb.2.trans (Nat.mul_le_mul_right _ ceil)⟩

def trim (p : ℕ) (b : Box) := dropBits b (b.h.log2 + 1 - p)

def times (p : ℕ) (a b : Box) :=
  trim p ⟨a.l * b.l, a.h * b.h, a.k + b.k⟩

theorem times_ok (p : ℕ) {a b : Box} {x y : ℕ} (ha : Holds a x) (hb : Holds b y) :
    Holds (times p a b) (x*y) := by
  apply drop_ok
  unfold Holds
  simp only [pow_add]
  constructor
  · convert Nat.mul_le_mul ha.1 hb.1 using 1
    ring
  · convert Nat.mul_le_mul ha.2 hb.2 using 1
    ring

/-- Little-endian bits allow structural induction without ever constructing x^n
in a certificate check. -/
def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * exponent bs

def ladder (p : ℕ) (a acc : Box) : List Bool → Box
  | [] => acc
  | b :: bs => ladder p (times p a a) (if b then times p acc a else acc) bs

theorem ladder_ok (p : ℕ) (bs : List Bool) {a acc : Box} {x y : ℕ}
    (ha : Holds a x) (hb : Holds acc y) :
    Holds (ladder p a acc bs) (y * x ^ exponent bs) := by
  induction bs generalizing a acc x y with
  | nil => simpa [ladder, exponent] using hb
  | cons b bs ih =>
    cases b
    · simpa [ladder, exponent, pow_mul, sq] using ih (times_ok p ha ha) hb
    · simpa [ladder, exponent, pow_add, pow_mul, sq, mul_assoc] using
        ih (times_ok p ha ha) (times_ok p hb ha)

abbrev Factor := ℕ × List Bool
def power (p : ℕ) (f : Factor) : Box :=
  if f.1 = 2 then ⟨1,1,exponent f.2⟩
  else ladder p (trim p (exact f.1)) (exact 1) f.2

theorem power_ok (p : ℕ) (f : Factor) : Holds (power p f) (f.1 ^ exponent f.2) := by
  unfold power
  split
  · next h => simp [Holds, h]
  · simpa using ladder_ok p f.2 (show Holds (trim p (exact f.1)) f.1 from
      drop_ok (exact_ok _) _) (exact_ok 1)

def value : List Factor → ℕ
  | [] => 1
  | f :: fs => f.1 ^ exponent f.2 * value fs

def bounds (p : ℕ) : List Factor → Box
  | [] => exact 1
  | f :: fs => times p (power p f) (bounds p fs)

theorem bounds_ok (p : ℕ) (fs : List Factor) : Holds (bounds p fs) (value fs) := by
  induction fs with
  | nil => exact exact_ok 1
  | cons f fs ih => exact times_ok p (power_ok p f) ih

def align (k : ℕ) (b : Box) : Box :=
  if k < b.k then ⟨b.l * 2^(b.k-k), b.h * 2^(b.k-k), k⟩
  else if b.h.log2 < k-b.k then ⟨0, 1, k⟩
  else dropBits b (k-b.k)

theorem align_ok (k : ℕ) {b : Box} {x : ℕ} (hb : Holds b x) :
    Holds (align k b) x ∧ (align k b).k = k := by
  unfold align
  split
  · next h =>
    simp only [Holds, Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel h.le]
    exact ⟨hb, trivial⟩
  · next h =>
    split
    · next small =>
      have ub : b.h < 2^(k-b.k) :=
        lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) small)
      have hh := hb.2.trans (Nat.mul_le_mul_right (2^b.k) ub.le)
      rw [← pow_add, Nat.sub_add_cancel (le_of_not_gt h)] at hh
      simpa [Holds] using hh
    · exact ⟨drop_ok hb _, Nat.sub_add_cancel (le_of_not_gt h)⟩

abbrev Side := List (List Factor)
def total : Side → ℕ
  | [] => 0
  | fs :: rest => value fs + total rest

def boundSum (p k : ℕ) : Side → Box
  | [] => ⟨0,0,k⟩
  | fs :: rest =>
    let t := align k (bounds p fs)
    let r := boundSum p k rest
    ⟨t.l + r.l, t.h + r.h, k⟩

theorem sum_ok (p k : ℕ) (s : Side) :
    Holds (boundSum p k s) (total s) ∧ (boundSum p k s).k = k := by
  induction s with
  | nil => simp [Holds, total, boundSum]
  | cons fs rest ih =>
    obtain ⟨ht, he⟩ := align_ok k (bounds_ok p fs)
    obtain ⟨hr, hk⟩ := ih
    unfold Holds at ht hr
    rw [he] at ht
    rw [hk] at hr
    simp only [Holds, total, boundSum, Nat.add_mul]
    exact ⟨⟨Nat.add_le_add ht.1 hr.1, Nat.add_le_add ht.2 hr.2⟩, trivial⟩

theorem separated (p k : ℕ) (a b : Side)
    (test : (boundSum p k a).h < (boundSum p k b).l) : total a < total b := by
  obtain ⟨ha, ea⟩ := sum_ok p k a
  obtain ⟨hb, eb⟩ := sum_ok p k b
  unfold Holds at ha hb
  rw [ea] at ha
  rw [eb] at hb
  exact lt_of_le_of_lt ha.2 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right test (by positivity)) hb.1)

theorem agreed (p k : ℕ) (a b : Side)
    (ab : (boundSum p k a).h ≤ (boundSum p k b).l)
    (ba : (boundSum p k b).h ≤ (boundSum p k a).l) : total a = total b := by
  obtain ⟨ha, ea⟩ := sum_ok p k a
  obtain ⟨hb, eb⟩ := sum_ok p k b
  unfold Holds at ha hb
  rw [ea] at ha
  rw [eb] at hb
  exact le_antisymm (ha.2.trans ((Nat.mul_le_mul_right _ ab).trans hb.1))
    (hb.2.trans ((Nat.mul_le_mul_right _ ba).trans ha.1))


/-- An affine exponent contributes the same multiplier at every step. -/
theorem step_factor (x : ℚ) (hx : 0 < x) (b m i : ℤ) :
    x^(b + m*(i+1)) = x^(b + m*i) * x^m := by
  rw [← zpow_add₀ hx.ne']
  ring_nf

/-- The weighted total is bounded by the same rate when all terms are. -/
theorem rate_sum (c : ℚ) (terms : List (ℚ × ℚ))
    (h : ∀ t ∈ terms, c*t.1 ≤ t.2) :
    c * (terms.map Prod.fst).sum ≤ (terms.map Prod.snd).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (h t (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem rate_sum_upper (c : ℚ) (terms : List (ℚ × ℚ))
    (h : ∀ t ∈ terms, t.2 ≤ c*t.1) :
    (terms.map Prod.snd).sum ≤ c * (terms.map Prod.fst).sum := by
  induction terms with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (h t (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem persists {a a' b b' c : ℚ} (hc : 0 < c)
    (ha : c*a ≤ a') (hb : b' ≤ c*b) (gt : b < a) : b' < a' :=
  lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_mul_of_pos_left gt hc) ha)

/-- A bisection result is determined by its boundary. Reflect the index for a prefix. -/
theorem threshold (P : ℕ → Prop) (n cut : ℕ) (hcut : cut ≤ n+1)
    (step : ∀ i, i < n → P i → P (i+1))
    (left : 0 < cut → ¬ P (cut-1)) (right : cut ≤ n → P cut)
    (i : ℕ) (hi : i ≤ n) : P i ↔ cut ≤ i := by
  have extend (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) (ha : P a) : P b := by
    induction b, hab using Nat.le_induction with
    | base => exact ha
    | succ b _ ih => exact step b hb (ih (by omega))
  constructor
  · intro h
    by_contra! hlt
    exact left (by omega) (extend i (cut-1) (by omega) (by omega) h)
  · intro h
    exact extend cut i h hi (right (by omega))

#print axioms collect
#print axioms nested
#print axioms divide
#print axioms distribute
#print axioms remove_common
#print axioms step_factor
#print axioms rate_sum
#print axioms rate_sum_upper
#print axioms agreed
#print axioms threshold
#print axioms persists
#print axioms extract
#print axioms choose_eq
#print axioms gap
#print axioms stable
#print axioms quotient
#print axioms separated
end Products
