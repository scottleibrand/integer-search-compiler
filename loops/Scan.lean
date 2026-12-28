import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ScanProof

/-- The shift index survives even when several shifts collide. The table
    is expressed sparsely as all (bit, residue) pairs actually set. -/
def expected (q : ℕ) (shifts : List ℕ) :=
  shifts.zipIdx.map (fun a => (a.2,a.1 % q))

def lookupOK (q : ℕ) (shifts : List ℕ) (pairs : List (ℕ × ℕ)) :=
  pairs.isPerm (expected q shifts)

theorem lookup (q : ℕ) (shifts : List ℕ) (pairs : List (ℕ × ℕ))
    (h : lookupOK q shifts pairs = true) (x j : ℕ) :
    (j,x%q) ∈ pairs ↔ ∃ a ∈ shifts.zipIdx, a.2 = j ∧ (q:ℤ) ∣ (x:ℤ) - a.1 := by
  rw [(List.isPerm_iff.mp h).mem_iff]
  simp only [expected,List.mem_map, Prod.mk.injEq, ← Nat.modEq_iff_dvd]
  rfl

def direct (r start : ℕ) := if r &&& (r-1) = 0 then r >>> start else 0

theorem suffix (r start j : ℕ) :
    (direct r start).testBit j = true ↔ r = 2^(start+j) := by
  by_cases h : r=0
  · subst r; simp [direct]; exact (Nat.ne_of_gt (Nat.two_pow_pos _)).symm
  by_cases bit : r &&& (r-1) = 0
  · obtain ⟨i,e⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h).mp bit
    rw [direct,ite_eq_left bit,Nat.testBit_shiftRight,e,Nat.testBit_two_pow]
    simp
  · rw [direct,ite_eq_right bit]
    have no : r ≠ 2^(start+j) := fun e =>
      bit ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h).mpr ⟨_,e⟩)
    simp [no]

theorem suffix_mod (q x start j : ℕ) (small : 2^(start+j) < q) :
    (direct (x%q) start).testBit j = true ↔ (q:ℤ) ∣ (x:ℤ) - (↑((2:ℕ)^(start+j)) : ℤ) := by
  rw [suffix, ← Nat.modEq_iff_dvd]
  change x % q = _ ↔ _ % q = x % q
  rw [Nat.mod_eq_of_lt small, eq_comm]

/-- One correction after high-half multiplication. B can be 2^32 or 2^64. -/
theorem reciprocal (a q B : ℕ) (pos : 0 < q) (fits : a < B) :
    let z := a - q * (a * (B / q) / B)
    (if q ≤ z then z-q else z) = a % q := by
  let m := B / q
  let k := a*m / B
  have bp : 0 < B := by omega
  have h₁ : q*m ≤ B := Nat.mul_div_le _ _
  have h₂ : B < (m+1)*q := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)
  have h₃ : B*k ≤ a*m := Nat.mul_div_le _ _
  have h₄ : a*m < (k+1)*B := (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self k)
  have lo : q*k ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ bp
    nlinarith only [Nat.mul_le_mul_left a h₁,Nat.mul_le_mul_left q h₃]
  have hi : a < q*k + 2*q := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    nlinarith only [Nat.mul_le_mul_left a h₂.le,Nat.mul_lt_mul_of_pos_left h₄ pos,
                    Nat.mul_lt_mul_of_pos_left fits pos]
  let z := a - q*k
  have e : a = z + q*k := by unfold z; omega
  change (if q ≤ z then z-q else z) = a%q
  conv_rhs => rw [e,Nat.add_mul_mod_self_left]
  split
  · next ge => rw [Nat.mod_eq_sub_mod ge,Nat.mod_eq_of_lt (by omega : z-q < q)]
  · next lt => exact (Nat.mod_eq_of_lt (by omega : z < q)).symm

theorem affine (scale x bias q : ℕ) :
    (scale * (x%q) + bias)%q = (scale*x+bias)%q := by
  simp [Nat.add_mod,Nat.mul_mod]

def dot : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (b,w) :: xs => b*w + dot xs

theorem dot_mod (xs : List (ℕ × ℕ)) (q : ℕ) :
    dot (xs.map fun a => (a.1,a.2%q)) ≡ dot xs [MOD q] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,dot]
    exact (Nat.ModEq.mul_left a.1 (show a.2 % q ≡ a.2 [MOD q] from Nat.mod_mod ..)).add ih

#print axioms lookup
#print axioms suffix_mod
#print axioms reciprocal
#print axioms dot_mod
end ScanProof

namespace ScanProof

def weights (q scale : ℕ) := (List.range 8).map (fun j => scale*2^(8*j) % q)

def validRow (scale bias q inv b : ℕ) (w : List ℕ) :=
  decide (0 < q ∧ q < 2^31 ∧ inv = 2^32 / q ∧ b = bias%q ∧
    scale*(q-1)+bias < 2^32 ∧ b+255*w.sum < 2^32) && w == weights q scale

theorem valid_dot (scale bias q inv b : ℕ) (w : List ℕ)
    (h : validRow scale bias q inv b w = true) (bytes : ℕ → ℕ) :
    (b + dot (w.zipIdx.map fun a => (bytes a.2,a.1))) ≡
    (bias + dot ((List.range 8).map fun j => (bytes j,scale*2^(8*j)))) [MOD q] := by
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  rw [h.2,h.1.2.2.2.1]
  apply Nat.ModEq.add (show bias % q ≡ bias [MOD q] from Nat.mod_mod ..)
  exact dot_mod ((List.range 8).map fun j => (bytes j,scale*2^(8*j))) q

theorem combine (masks : List ℕ) (j : ℕ) :
    (masks.foldr (· ||| ·) 0).testBit j = true ↔ ∃ m ∈ masks, m.testBit j = true := by
  induction masks with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or, ih]

#print axioms valid_dot
#print axioms combine

def packedFits (scale bias : ℕ) (w : List ℕ) :=
  decide (scale*(2^24-1) + bias + 255*(w.drop 3).sum < 2^32)

theorem low_bytes (x : ℕ) :
    x % 2^24 = x % 256 + 256*(x / 256 % 256) + 65536*(x / 65536 % 256) := by
  omega

/-- The first three bytes can be combined before visiting any modulus.
    The other five weights are the original reduced coefficients. -/
theorem packed_dot (scale bias q b0 b1 b2 rest : ℕ) :
    (scale*(b0+256*b1+65536*b2) + bias + rest) ≡
      (bias%q + b0*(scale%q) + b1*((scale*256)%q) +
        b2*((scale*65536)%q) + rest) [MOD q] := by
  have reduced (x : ℕ) : x % q ≡ x [MOD q] := Nat.mod_mod ..
  have h := ((((reduced bias).add ((reduced scale).mul_left b0)).add
      ((reduced (scale*256)).mul_left b1)).add
      ((reduced (scale*65536)).mul_left b2)).add (Nat.ModEq.refl rest)
  exact (show scale*(b0+256*b1+65536*b2)+bias+rest =
    bias+b0*scale+b1*(scale*256)+b2*(scale*65536)+rest by ring) ▸ h.symm

/-- The compile-time bound covers every packed input, before reduction. -/
theorem packed_bound (scale bias lo : ℕ) (bytes : ℕ → ℕ) (w : List ℕ)
    (l : lo < 2^24) (h : ∀ j, bytes j ≤ 255) :
    scale*lo + bias + dot (w.zipIdx.map fun a => (bytes (a.2+3),a.1)) ≤
      scale*(2^24-1) + bias + 255*w.sum := by
  have bound (v : List ℕ) (i : ℕ) :
      dot ((v.zipIdx i).map fun a => (bytes (a.2+3),a.1)) ≤ 255*v.sum := by
    induction v generalizing i with
    | nil => simp [dot]
    | cons x xs ih =>
      simp only [List.zipIdx_cons, List.map_cons, dot, List.sum_cons, Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right x (h (i+3))) (ih _)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left scale (by omega)) bias) (bound w 0)

#print axioms low_bytes
#print axioms packed_dot
#print axioms packed_bound
end ScanProof
