import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Discrete affine paths and the price certificate for capped equal payments. -/
namespace PathBounds

abbrev Guard := ℤ × ℤ
def check (lo hi : ℤ) (g : Guard) : Bool :=
  decide (0 ≤ g.1*lo+g.2) && decide (0 ≤ g.1*hi+g.2)

theorem between {a b x l r : ℤ} (hl : l ≤ x) (hr : x ≤ r)
    (left : 0 ≤ a*l+b) (right : 0 ≤ a*r+b) : 0 ≤ a*x+b := by
  rcases le_total 0 a with h|h
  · exact left.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl h) _)
  · exact right.trans (add_le_add_left (mul_le_mul_of_nonpos_left hr h) _)

theorem valid (gs : List Guard) {x l r : ℤ} (hl : l ≤ x) (hr : x ≤ r)
    (h : gs.all (check l r) = true) : ∀ g ∈ gs, 0 ≤ g.1*x + g.2 := by
  intro g hg
  have ok := List.all_eq_true.mp h g hg
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact between hl hr ok.1 ok.2

theorem strict (v : ℤ) : 0 < v ↔ 0 ≤ v-1 := by omega

theorem stop (a b x : ℤ) (ha : a < 0) : 0 ≤ a*x+b ↔ x ≤ b / (-a) := by
  rw [Int.le_ediv_iff_mul_le (by omega : 0 < -a), mul_neg, mul_comm]
  omega

theorem split (lo mid hi x : ℤ) (a : lo ≤ x) (b : x ≤ hi) :
    (lo ≤ x ∧ x ≤ mid) ∨ (mid+1 ≤ x ∧ x ≤ hi) := by omega

theorem cell (n k x : ℕ) (hn : 0 < n) (a : k*n ≤ x) (b : x < (k+1)*n) :
    x/n = k := by
  have l := (Nat.le_div_iff_mul_le hn).mpr a
  have r := (Nat.div_lt_iff_lt_mul hn).mpr b
  omega

end PathBounds

namespace Shares

/-- At price p each supporter contributes up to p, limited by their balance. -/
def paid (xs : List ℚ) (p : ℚ) : ℚ := (xs.map (fun x => min x p)).sum

theorem cap_upper (xs : List ℚ) (p : ℚ) : paid xs p ≤ xs.length*p := by
  induction xs with
  | nil => simp [paid]
  | cons x xs ih =>
    unfold paid at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    linarith [min_le_right x p]

theorem funds_upper (xs : List ℚ) (p : ℚ) : paid xs p ≤ xs.sum := by
  induction xs with
  | nil => simp [paid]
  | cons x xs ih => exact add_le_add (min_le_left x p) ih

theorem witness (low high : List ℚ) (p : ℚ) :
    paid (low++high) p ≤ low.sum + high.length*p := by
  unfold paid
  rw [List.map_append, List.sum_append]
  exact add_le_add (funds_upper _ _) (cap_upper _ _)

theorem tight (low high : List ℚ) (p : ℚ)
    (hl : ∀ x ∈ low, x ≤ p) (hh : ∀ x ∈ high, p ≤ x) :
    paid (low++high) p = low.sum + high.length*p := by
  have h1 : paid low p = low.sum := by
    induction low with
    | nil => simp [paid]
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at hl
      exact congrArg₂ (· + ·) (min_eq_left hl.1) (ih hl.2)
  have h2 : paid high p = high.length*p := by
    induction high with
    | nil => simp [paid]
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at hh
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [add_comm]
      exact congrArg₂ (· + ·) (min_eq_right hh.1) (ih hh.2)
  unfold paid
  rw [List.map_append, List.sum_append]
  exact congrArg₂ (· + ·) h1 h2

/-- A tight witness with at least one capped contributor gives the minimum price. -/
theorem minimal (low high : List ℚ) (p cost : ℚ) (hn : 0 < high.length)
    (hl : ∀ x ∈ low, x ≤ p) (hh : ∀ x ∈ high, p ≤ x)
    (eq : low.sum + high.length*p = cost) :
    paid (low++high) p = cost ∧ ∀ q, paid (low++high) q ≥ cost → p ≤ q := by
  refine ⟨(tight low high p hl hh).trans eq, ?_⟩
  intro q h
  have h' := witness low high q
  apply le_of_mul_le_mul_left _ (show 0 < (high.length : ℚ) by positivity)
  linarith

/-- A challenger cannot beat a winning normalized price r when even an
optimistic cap/funds partition requires at least r. The subset can be arbitrary. -/
theorem challenger (low high : List ℚ) (r q cost : ℚ) (hn : 0 < high.length)
    (hc : 0 < cost) (bound : low.sum + high.length*(cost*r) ≤ cost)
    (funded : cost ≤ paid (low++high) (cost*q)) : r ≤ q := by
  have h := witness low high (cost*q)
  have mult : 0 < (high.length : ℚ) * cost := by positivity
  apply le_of_mul_le_mul_left _ mult
  linarith

theorem challenger_strict (low high : List ℚ) (r q cost : ℚ)
    (hc : 0 < cost) (bound : low.sum + high.length*(cost*r) < cost)
    (funded : cost ≤ paid (low++high) (cost*q)) : r < q := by
  have h := witness low high (cost*q)
  by_contra! hq
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hc.le)
    (show 0 ≤ (high.length : ℚ) by positivity)
  linarith

theorem unavailable (xs : List ℚ) (p c : ℚ) (h : xs.sum < c) : paid xs p < c :=
  lt_of_le_of_lt (funds_upper xs p) h

theorem update (money price scale n : ℚ) (hd : 0 < scale) (hn : 0 < n) :
    money / scale - min (money / scale) (price / (scale*n)) =
      max 0 ((money*n-price)/(scale*n)) := by
  have h : (money*n-price)/(scale*n) = money/scale-price/(scale*n) := by
    field_simp
  rw [h]
  rcases le_total (money/scale) (price/(scale*n)) with hp|hp
  · rw [min_eq_left hp, sub_self, max_eq_left (sub_nonpos.mpr hp)]
  · rw [min_eq_right hp, max_eq_right (sub_nonneg.mpr hp)]

theorem compare (a b c d : ℚ) (hc : 0 < c) (hd : 0 < d) :
    a/c ≤ b/d ↔ a*d ≤ b*c := div_le_div_iff₀ hc hd

end Shares
#print axioms PathBounds.valid
#print axioms PathBounds.stop
#print axioms PathBounds.cell
#print axioms Shares.minimal
#print axioms Shares.challenger
#print axioms Shares.challenger_strict
#print axioms Shares.update

namespace IntegralAddOne

/-- A fixed-budget output summarized by total cost, the first budget
permitting an extra project, and a tag for the funding set. -/
structure Result where
  spent : ℕ
  extendAt : ℕ
  tag : ℕ

/-- k is the next integer per-voter allowance. The actual authorization B
stays fixed as the virtual allowance increases. -/
inductive Finish (f : ℕ → Result) (n B : ℕ) : Result → ℕ → Result → Prop where
  | done {w k} (h : B < w.extendAt) : Finish f n B w k w
  | over {w k} (go : w.extendAt ≤ B) (h : B < (f (k*n)).spent) :
      Finish f n B w k w
  | take {w k z} (go : w.extendAt ≤ B) (h : (f (k*n)).spent ≤ B)
      (next : Finish f n B (f (k*n)) (k+1) z) : Finish f n B w k z

theorem unique {f : ℕ → Result} {n B w k p q} (a : Finish f n B w k p)
    (b : Finish f n B w k q) : p = q := by
  induction a generalizing q with
  | done => cases b <;> first | rfl | omega
  | over => cases b <;> first | rfl | omega
  | take go h _ ih =>
    cases b with
    | done => omega
    | over => omega
    | take _ _ next => exact ih next

/-- A completed run is valid through a budget interval when its endpoints
follow its acceptance, rejection and exhaustion tests. -/
theorem through {f : ℕ → Result} {n L H B w k z} (l : L ≤ B) (h : B ≤ H)
    (low : Finish f n L w k z)
    (cost : ∀ j, k ≤ j → (f (j*n)).spent ≤ L ∨ H < (f (j*n)).spent)
    (ex : ∀ j, k ≤ j → (f (j*n)).extendAt ≤ L ∨ H < (f (j*n)).extendAt)
    (first : w.extendAt ≤ L ∨ H < w.extendAt) :
    Finish f n B w k z := by
  induction low with
  | done => exact .done (by omega)
  | @over w k go bad =>
    have := cost k (by omega)
    exact .over (go.trans l) (by omega)
  | @take w k z go ok _ ih =>
    exact .take (go.trans l) (ok.trans l)
      (ih (fun j hj => cost j (by omega)) (fun j hj => ex j (by omega)) (ex k le_rfl))

/-- The following implication consumes a separately checked fixed-budget
profile. Tags 0 and 1 denote the park and sports-field outcomes respectively. -/
def park : Result := ⟨835790,972690,0⟩
def field : Result := ⟨1155790,1265790,1⟩

set_option maxRecDepth 12000 in
theorem swiecie (f : ℕ → Result)
    (before : ∀ x, 1070000 ≤ x → x ≤ 1373752 → f x = park)
    (after : f 1373922 = field)
    (B : ℕ) (lo : 1070000 ≤ B) (hi : B < 1265790) :
    Finish f 2673 B (f B) (B/2673 + 1) (if B < 1155790 then park else field) := by
  have loop (d k : ℕ) (hk : k + d = 514) (hl : 1070000 ≤ k*2673) :
      Finish f 2673 B park k (if B < 1155790 then park else field) := by
    induction d generalizing k with
    | zero =>
      have e : k * 2673 = 1373922 := by omega
      have eq : f (k*2673) = field := e ▸ after
      split
      · next h =>
        apply Finish.over
        · change 972690 ≤ B
          omega
        · rw [eq]
          exact h
      · next h =>
        apply Finish.take
        · change 972690 ≤ B
          omega
        · rw [eq]
          exact Nat.le_of_not_lt h
        · rw [eq]
          exact Finish.done hi
    | succ d ih =>
      have eq := before (k*2673) hl (by omega)
      apply Finish.take
      · change 972690 ≤ B
        omega
      · rw [eq]
        change 835790 ≤ B
        omega
      · rw [eq]
        exact ih (k+1) (by omega) (hl.trans (Nat.mul_le_mul_right 2673 (Nat.le_succ k)))
  rw [before B lo (by omega)]
  exact loop (514-(B/2673+1)) _ (by omega) (by omega)

end IntegralAddOne
#print axioms IntegralAddOne.swiecie
#print axioms IntegralAddOne.unique

namespace StepGrid

def first (o t s : ℕ) := (t-o-1)/s+1

theorem hit {o t s : ℕ} (ht : o < t) (hs : 0 < s) :
    t ≤ o + first o t s * s ∧ o + first o t s * s < t+s ∧
      ∀ i < first o t s, o + i*s < t := by
  unfold first
  have a := Nat.div_mul_le_self (t-o-1) s
  have b := Nat.lt_div_mul_add (a := t-o-1) hs
  rw [Nat.add_mul, one_mul]
  refine ⟨by omega, by omega, ?_⟩
  intro i hi
  have h := Nat.mul_le_mul_right s (Nat.le_of_lt_succ hi)
  omega

theorem block {d l s : ℕ} (hl : 0 < l) (h : l ≤ s)
    (endAt : d/l = 0 ∨ s ≤ d/(d/l)) : d/s = d/l := by
  have h' := Nat.div_le_div_left h hl (a := d)
  rcases endAt with hz|he
  · exact le_antisymm h' (hz.symm ▸ Nat.zero_le _)
  · by_cases hz : d/l = 0
    · exact le_antisymm h' (hz.symm ▸ Nat.zero_le _)
    have m := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hz)).mp he
    rw [Nat.mul_comm] at m
    exact le_antisymm h' ((Nat.le_div_iff_mul_le (hl.trans_le h)).mpr m)

theorem cut {o t r s : ℕ} (hr : o < r) :
    o + first o t s * s < r ↔ s ≤ (r-o-1)/first o t s := by
  rw [Nat.le_div_iff_mul_le (show 0 < first o t s by exact Nat.succ_pos _),Nat.mul_comm]
  omega

/-- The rule stops at the first exhaustive allocation. This implication
requires the extracted funding profile, including affordability. -/
theorem sameBudget (event : ℕ → Option Bool)
    (early : ∀ v, 1066618 ≤ v → v < 1413668 → event v = none)
    (late : ∀ v, 1413668 ≤ v → v < 1446088 → event v = some (decide (v < 1419344)))
    {o s : ℕ} (lo : 1066618 ≤ o) (hi : o < 1413668) (hs : 0 < s) (limit : s ≤ 32420) :
    (∀ i < first o 1413668 s, event (o+i*s) = none) ∧
    event (o+first o 1413668 s*s) =
      some (decide (s ≤ (1419344-o-1)/first o 1413668 s)) := by
  obtain ⟨a,b,c⟩ := hit hi hs
  refine ⟨fun i h => early _ (by omega) (c i h), ?_⟩
  rw [late _ a (by omega)]
  simp only [cut (show o < 1419344 by omega)]

theorem one_two :
    1069860 + first 1069860 1413668 3242 * 3242 = 1416754 ∧
    1069860 + first 1069860 1413668 6484 * 6484 = 1419996 := by decide +kernel

end StepGrid
#print axioms StepGrid.block
#print axioms StepGrid.sameBudget
#print axioms StepGrid.one_two

namespace Shares

/-- Each debit leaves a nonnegative balance no larger than the old one. -/
theorem falls (b p : ℚ) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    0 ≤ b - min b p ∧ b - min b p ≤ b :=
  ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min hb hp)⟩

theorem decreasing {xs ys : List ℚ} (h : List.Forall₂ (· ≤ ·) xs ys) (p : ℚ) :
    paid xs p ≤ paid ys p := by
  induction h with
  | nil => exact le_rfl
  | cons h _ ih => exact add_le_add (min_le_min h le_rfl) ih

/-- Old lower bounds on a normalized price also hold in later rounds. -/
theorem reuse {xs ys : List ℚ} {cost r : ℚ}
    (h : List.Forall₂ (· ≤ ·) xs ys)
    (bound : ∀ q, cost ≤ paid ys (cost*q) → r ≤ q) :
    ∀ q, cost ≤ paid xs (cost*q) → r ≤ q :=
  fun q hq => bound q (hq.trans (decreasing h _))

theorem grouped (b p : ℚ) (n : ℕ) :
    paid (List.replicate n b) p = n * min b p := by
  induction n with
  | zero => simp [paid]
  | succ n ih =>
    unfold paid at *
    rw [List.replicate_succ,List.map_cons,List.sum_cons,ih]
    push_cast
    ring
end Shares

#print axioms Shares.reuse
#print axioms Shares.grouped
#print axioms IntegralAddOne.through
