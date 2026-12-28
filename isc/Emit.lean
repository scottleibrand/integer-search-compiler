import Std

/- Models of the loops accepted by isc/emit.py, and the identities that remove them. -/
namespace Emit

/-- `for i in range(s, s+n): if hit(i): return i`. None means the loop ran out. -/
def search (hit : Int → Bool) (i : Int) : Nat → Option Int
  | 0 => none
  | n+1 => if hit i then some i else search hit (i+1) n

/-- `for i in range(s, s+n): total += f(i)`. -/
def total (f : Int → Int) (i : Int) : Nat → Int → Int
  | 0, acc => acc
  | n+1, acc => total f (i+1) n (acc + f i)

/-- `for x in xs: for y in ys: if hit(x, y): total += 1`. -/
def pairs (hit : Int → Int → Bool) (xs ys : List Int) : Int :=
  xs.foldl (fun t x => ys.foldl (fun t y => if hit x y then t+1 else t) t) 0

/-- Documented results of `bisect` on a sorted list. The library itself is trusted. -/
def bisectRight (ys : List Int) (v : Int) : Int := ys.countP (fun y => decide (y ≤ v))
def bisectLeft (ys : List Int) (v : Int) : Int := ys.countP (fun y => decide (y < v))
def sorted (ys : List Int) := ys.mergeSort (fun a b => decide (a ≤ b))

theorem search_none (hit : Int → Bool) (n : Nat) (s : Int)
    (h : ∀ i, s ≤ i → i < s+n → hit i = false) : search hit s n = none := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [search, h s (by omega) (by omega)]
    exact ih (s+1) (fun i a b => h i (by omega) (by omega))

theorem search_some (hit : Int → Bool) (n : Nat) (s f : Int) (lo : s ≤ f) (hi : f < s+n)
    (yes : hit f = true) (before : ∀ i, s ≤ i → i < f → hit i = false) :
    search hit s n = some f := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [search]
    by_cases e : s = f
    · subst e; simp [yes]
    · rw [before s (by omega) (by omega)]
      exact ih (s+1) (by omega) (by omega) (fun i a b => before i (by omega) b)

/-- A rising line first becomes nonnegative at the ceiling. A flat or falling
line is nonnegative at the start of the range or never. -/
theorem crossing (hit : Int → Bool) (a b s e : Int)
    (h : ∀ i, hit i = true ↔ 0 ≤ a*i + b) :
    search hit s (e-s).toNat =
      (let f := if a > 0 then max s (-(Int.fdiv b a)) else s
       if f < e ∧ hit f = true then some f else none) := by
  have no (i : Int) (q : ¬ 0 ≤ a*i+b) : hit i = false := by
    cases t : hit i
    · rfl
    · exact absurd ((h i).mp t) q
  by_cases ha : a > 0
  · simp only [ha, ite_true]
    have key (i : Int) : 0 ≤ a*i+b ↔ -(Int.fdiv b a) ≤ i := by
      rw [Int.fdiv_eq_ediv_of_nonneg b (by omega)]
      have m := Int.le_ediv_iff_mul_le (a := -i) (b := b) ha
      rw [Int.neg_mul, Int.mul_comm] at m
      omega
    generalize -(Int.fdiv b a) = c at key ⊢
    have yes : hit (max s c) = true := (h _).mpr ((key _).mpr (by omega))
    by_cases l : max s c < e
    · rw [ite_eq_left ⟨l, yes⟩]
      exact search_some _ _ _ _ (by omega) (by omega) yes
        (fun i p q => no i (fun r => by have := (key i).mp r; omega))
    · rw [ite_eq_right (fun q => l q.1)]
      exact search_none _ _ _ (fun i p q => no i (fun r => by have := (key i).mp r; omega))
  · simp only [ha, ite_false]
    by_cases y : s < e ∧ hit s = true
    · rw [ite_eq_left y]
      exact search_some _ _ _ _ (by omega) (by omega) y.2 (fun i p q => by omega)
    · rw [ite_eq_right y]
      refine search_none _ _ _ (fun i p q => no i (fun r => y ⟨by omega, (h s).mpr ?_⟩))
      have := Int.mul_le_mul_of_nonpos_left (show a ≤ 0 by omega) p
      omega

/-- `crossing` for any spelling of the root and the stop. -/
theorem crossing_at (hit : Int → Bool) (a b s e f stop : Int)
    (h : ∀ i, hit i = true ↔ 0 ≤ a*i + b)
    (hf : f = if a > 0 then max s (-(Int.fdiv b a)) else s) (he : stop = e) :
    search hit s (e-s).toNat = if f < stop ∧ hit f = true then some f else none := by
  subst hf he
  exact crossing hit a b s stop h

theorem triangle_step (n : Nat) :
    Int.fdiv (((n+1 : Nat) : Int) * (((n+1 : Nat) : Int) - 1)) 2 =
      Int.fdiv ((n : Int) * ((n : Int) - 1)) 2 + n := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega), Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have : ((n+1 : Nat) : Int) * (((n+1 : Nat) : Int) - 1) = (n : Int) * ((n : Int) - 1) + n * 2 := by
    grind
  rw [this, Int.add_mul_ediv_right _ _ (by omega)]

theorem series_nat (f : Int → Int) (a c : Int) (n : Nat) (s acc : Int)
    (h : ∀ k : Int, f (s+k) = a*k + c) :
    total f s n acc = acc + a * Int.fdiv ((n : Int) * ((n : Int) - 1)) 2 + c*n := by
  induction n generalizing s acc c with
  | zero => simp [total]
  | succ n ih =>
    have h0 : f s = c := by have := h 0; simpa using this
    rw [total, ih (a+c) (s+1) (acc + f s) (by intro k; have := h (1+k); grind), triangle_step, h0]
    grind

theorem series (f : Int → Int) (a c s e acc n : Int)
    (h : ∀ k : Int, f (s+k) = a*k + c) (hn : n = max 0 (e-s)) :
    total f s (e-s).toNat acc = acc + a * Int.fdiv (n * (n-1)) 2 + c*n := by
  rw [series_nat f a c _ s acc h]
  have : (((e-s).toNat : Nat) : Int) = n := by omega
  rw [this]

theorem inner (p : Int → Bool) (ys : List Int) (t : Int) :
    ys.foldl (fun t y => if p y then t+1 else t) t = t + ys.countP p := by
  induction ys generalizing t with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    split <;> simp_all <;> omega

theorem outer (g : Int → Int) (xs : List Int) (t : Int) :
    xs.foldl (fun t x => t + g x) t = t + (xs.map g).sum := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; omega

theorem pairs_right (hit : Int → Int → Bool) (v : Int → Int) (xs ys : List Int)
    (h : ∀ x y, hit x y = true ↔ y ≤ v x) :
    pairs hit xs ys = (xs.map fun x => bisectRight (sorted ys) (v x)).sum := by
  unfold pairs
  simp only [inner]
  rw [outer (fun x => (ys.countP (hit x) : Int)), Int.zero_add]
  congr 1
  apply List.map_congr_left
  intro x _
  unfold bisectRight sorted
  rw [(List.mergeSort_perm ys _).countP_eq]
  congr 2
  funext y
  rw [Bool.eq_iff_iff, h, decide_eq_true_eq]

theorem pairs_left (hit : Int → Int → Bool) (v : Int → Int) (xs ys : List Int)
    (h : ∀ x y, hit x y = true ↔ v x ≤ y) :
    pairs hit xs ys =
      (xs.map fun x => ((sorted ys).length : Int) - bisectLeft (sorted ys) (v x)).sum := by
  unfold pairs
  simp only [inner]
  rw [outer (fun x => (ys.countP (hit x) : Int)), Int.zero_add]
  congr 1
  apply List.map_congr_left
  intro x _
  unfold bisectLeft sorted
  rw [(List.mergeSort_perm ys _).countP_eq, List.length_mergeSort,
      List.length_eq_countP_add_countP (fun y => decide (y < v x))]
  have : hit x = fun y => decide ¬ (decide (y < v x) = true) := by
    funext y
    rw [Bool.eq_iff_iff, h]
    simp
  rw [this]
  omega
end Emit
