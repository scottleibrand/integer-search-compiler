import Std

/- Algebra behind selecting and reducing variable-length lists. These lemmas
   do not model the C++ memory layout or instruction semantics. -/
namespace VariableScan

/-- Stop indices beyond the end agree with a clipped prefix. -/
theorem clip {α : Type} (xs : List α) (stop : Nat) :
    xs.take (min stop xs.length) = xs.take stop := by
  induction xs generalizing stop with
  | nil => simp
  | cons a xs ih =>
    cases stop with
    | zero => simp
    | succ n => simp [Nat.succ_min_succ, ih]

/-- A group of stride s contains exactly the earlier entries of that
    group when truncated at the anchor's quotient. -/
theorem groupPrefix (s g i k : Nat) (small : g < s) :
    (g+k*s)%s = g ∧ (i < (g+k*s)/s ↔ g+i*s < g+k*s) := by
  have pos : 0 < s := by omega
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small,
      Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt small, Nat.zero_add,
      Nat.add_lt_add_iff_left]
  exact ⟨rfl, fun h => Nat.mul_lt_mul_of_pos_right h pos, Nat.lt_of_mul_lt_mul_right⟩

/-- Same full masks in the same order when two consecutive runs are executed
    separately. The row function may include validity and a threshold. -/
theorem runs {α β γ : Type} (f : α → List β → γ) (xs ys : List α)
    (ps qs : List β) (n m : Nat) :
    ((xs.map (fun x => (x, ps.take n))) ++ (ys.map (fun y => (y, qs.take m)))).map
        (fun u => f u.1 u.2) =
      xs.map (fun x => f x (ps.take (min n ps.length))) ++
      ys.map (fun y => f y (qs.take (min m qs.length))) := by
  simp [clip, Function.comp_def]

/-- Move a fixed high word into a precomputed bias, then reduce the high
    part of the low word. B = 2^64, R = 2^bits. -/
theorem folded (a b H B hi R lo q : Nat) :
    (a*(H*B + (hi*R+lo)) + b)%q =
    (a*lo + (((a*B)%q * (H%q) + b)%q) + hi*((a*R)%q))%q := by
  have orig : ((a*B)%q * (H%q) + b)%q = (a*B*H+b)%q := by
    rw [← Nat.mod_add_mod _ q b, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mod_add_mod]
  have tail : hi*((a*R)%q)%q = hi*(a*R)%q := Nat.mul_mod_mod _ _ _
  rw [orig, ← Nat.add_mod_mod _ (hi*((a*R)%q)), tail,
      Nat.add_mod_mod, ← Nat.mod_add_mod (a*lo + (a*B*H+b)%q) q,
      Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add, Nat.mul_add]
  congr 1
  ac_rfl

/-- A square beyond the cutoff in the emitter satisfies the strict
    guard in Reciprocal.upper_lt whenever a true target was hit. -/
theorem guard {B q t ceiling v : Nat} (fit : ceiling < B) (bound : v ≤ ceiling)
    (hit : v%q ≤ t) (large : t*B/(B-ceiling) < q) :
    v%q*B + v*q < q*B := by
  have h := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt fit)).mp large
  rw [Nat.mul_sub, Nat.mul_comm q ceiling] at h
  have a := Nat.mul_le_mul_right B hit
  have b := Nat.mul_le_mul_right q bound
  omega

#print axioms clip
#print axioms groupPrefix
#print axioms runs
#print axioms folded
#print axioms guard
end VariableScan

namespace VariableScan

/-- An arbitrary origin H*B+L can move into the residue bias, including
    when adding the offset crosses the word boundary. -/
theorem window (a b H B L hi R lo q : Nat) :
    (a*((H*B+L)+(hi*R+lo)) + b)%q =
    (a*lo + (((a*B)%q * (H%q) + (a*L+b))%q) + hi*((a*R)%q))%q := by
  rw [← folded]
  simp only [Nat.mul_add]
  congr 1
  ac_rfl

/-- The pre-reduced origin representation fits a 128-bit temporary. -/
theorem fits {a b H L q : Nat} (ha : a < 2^32) (hb : b < 2^32) (hl : L < 2^64)
    (hq : 0 < q) (limit : q < 2^36) :
    (a*2^64)%q * (H%q) + (a*L+b) < 2^128 := by
  have u := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_trans (Nat.mod_lt (a*2^64) hq) limit))
    (Nat.le_of_lt (Nat.lt_trans (Nat.mod_lt H hq) limit))
  have v := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hl)
  omega

/-- Every global index in the requested window has exactly one local
    index. A fitting length suffices even when the global end is wider. -/
theorem localIndex {start n x : Nat} (h : start ≤ x ∧ x < start+n) (hn : n ≤ 2^64) :
    x-start < 2^64 ∧ x-start < n ∧ start+(x-start)=x ∧
      ∀ j, start+j=x → j=x-start := by
  constructor
  · omega
  refine ⟨by omega, by omega, ?_⟩
  intro j e
  omega

#print axioms window
#print axioms fits
#print axioms localIndex
end VariableScan
