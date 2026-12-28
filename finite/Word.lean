import finite.RankTail

/- Projection and recovery for the native arithmetic pass. No mathlib. -/
namespace WordCount
open RankTail
abbrev B : Nat := 2^64
abbrev low := UInt64.ofNat

theorem recover (n : Nat) (h : n < B) : (low n).toNat = n := by
  exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt h)

-- Integer circuits may subtract below zero. Tests and division are absent.
inductive Expr where
  | var (i : Nat)
  | add (a b : Expr)
  | sub (a b : Expr)
  | mul (a b : Expr)

def Expr.eval (v : Nat → Int) : Expr → Int
  | .var i => v i
  | .add a b => eval v a + eval v b
  | .sub a b => eval v a - eval v b
  | .mul a b => eval v a * eval v b

def Expr.run (v : Nat → UInt64) : Expr → UInt64
  | .var i => v i
  | .add a b => run v a + run v b
  | .sub a b => run v a - run v b
  | .mul a b => run v a * run v b

theorem projected (v : Nat → Int) (e : Expr) :
    e.run (UInt64.ofInt ∘ v) = UInt64.ofInt (e.eval v) := by
  induction e <;> simp_all [Expr.run, Expr.eval, UInt64.ofInt_add, UInt64.ofInt_mul,
    Int.sub_eq_add_neg, UInt64.ofInt_neg, UInt64.sub_eq_add_neg]

theorem unsigned (v : Nat → Int) (e : Expr) (n : Nat)
    (eq : e.eval v = ↑n) (h : n < B) : (e.run (UInt64.ofInt ∘ v)).toNat = n := by
  unfold B at h
  rw [projected, eq]
  have : UInt64.ofInt (↑n) = low n := by
    simp [UInt64.ofInt, low, Int.emod_eq_of_lt (by omega : (0:Int) ≤ ↑n) (by omega : (↑n:Int) < 18446744073709551616)]
  rw [this, recover _ h]

-- Checking the total is decisive for nonnegative bins, even above one word.
theorem mass (xs : List Nat)
    (h : (xs.map fun n => (low n).toNat).sum = xs.sum) :
    xs.map (fun n => (low n).toNat) = xs := by
  have le (ys : List Nat) : (ys.map fun n => (low n).toNat).sum ≤ ys.sum := by
    induction ys with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,low,UInt64.toNat_ofNat']
      exact Nat.add_le_add (Nat.mod_le ..) ih
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e := le xs
    have d : (low x).toNat ≤ x := by rw [UInt64.toNat_ofNat']; exact Nat.mod_le ..
    simp only [List.map_cons,List.sum_cons] at h ⊢
    rw [show (low x).toNat = x by omega, ih (by omega)]

-- High word increments exactly on a descent, for the cumulative sum of
-- RESIDUES. Combine with mass for checked lifting or recover for static lifting.
theorem carry (a b : UInt64) :
    a.toNat + (b-a).toNat = b.toNat + (if b < a then B else 0) := by
  simp only [UInt64.toNat_sub,UInt64.lt_iff_toNat_lt,B]
  have := a.toNat_lt
  have := b.toNat_lt
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2^64-a.toNat+b.toNat = b.toNat-a.toNat + 2^64 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

theorem delta (c d : Nat) : (low (c+d) - low c).toNat = (low d).toNat := by
  unfold low
  rw [UInt64.ofNat_add, UInt64.add_comm, UInt64.add_sub_cancel]

-- Compiled rank recurrence. The two live rows satisfy this balance even
-- when either side wraps, at any negative or positive cutoff.
theorem row (m n : Nat) (k : Int) :
    low (words m n k) + low (words (m+1) n (k-↑(m+1))) -
    low (words m n (k-↑(n+(m+1)))) = low (words (m+1) n k) := by
  rw [← UInt64.ofNat_add, ← balance, UInt64.ofNat_add, UInt64.add_sub_cancel]

def point (m n : Nat) (k : Int) := words m n k - words m n (k-1)

theorem mono (m n : Nat) (k : Int) : words m n (k-1) ≤ words m n k := by
  rw [enumerate, enumerate]
  generalize scores m n = xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [tally,List.filter_cons] at *
    split <;> split <;> simp_all <;> omega

theorem point_step (m n : Nat) (k : Int) :
    point (m+1) (n+1) k = point m (n+1) k + point (m+1) n (k-↑(m+1)) := by
  have := mono m (n+1) k
  have := mono (m+1) n (k-↑(m+1))
  unfold point
  rw [words.eq_3,words.eq_3 (k-1) m n,
      show k-1-↑(m+1) = k-↑(m+1)-1 by omega]
  omega

theorem length_ratio (m n : Nat) :
    (scores m (n+1)).length * (n+1) = (scores (m+1) n).length * (m+1) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => simp [scores]
    | succ n ih =>
      simp only [scores.eq_1,scores.eq_3,List.length_append,List.length_map,
        List.length_cons,List.length_nil] at *
      omega
  | succ m ih =>
    induction n with
    | zero =>
      have e := ih 0
      simp only [scores.eq_2,scores.eq_3,List.length_append,List.length_map,
        List.length_cons,List.length_nil] at *
      omega
    | succ n jh =>
      have e := ih (n+1)
      rw [scores.eq_3 m (n+1), scores.eq_3 (m+1) n,
          List.length_append,List.length_map,List.length_append,List.length_map,
          Nat.add_mul,Nat.add_mul, e, Nat.mul_succ _ (n+1),jh,Nat.mul_succ (scores (m+1) (n+1)).length (m+1)]
      omega

-- Mark one X and flip it to Y. From a fixed score k the flipped score
-- determines the mark. Induct on the first letter. The extra top term
-- on the right is the case where the first X itself is marked.
theorem mark (m n : Nat) (k : Int) :
    point (m+1) n k * (m+1) + words m (n+1) (k-↑n-1) ≤ words m (n+1) (k+↑m) := by
  induction m generalizing n k with
  | zero =>
    induction n generalizing k with
    | zero =>
      simp [point,words]
      split <;> split <;> omega
    | succ n ih =>
      have e := ih (k-1)
      rw [point_step]
      simp only [Nat.zero_add, Nat.mul_one, point, words.eq_1,Int.natCast_zero,
          Int.natCast_succ, Int.add_zero, Int.zero_add] at *
      rw [show k-(↑n+1)-1 = k-1-↑n-1 by omega]
      by_cases p : 0 ≤ k <;> by_cases q : 0 ≤ k-1 <;> simp only [p,q,ite_true,ite_false] at e ⊢ <;> omega
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      have l := length_ratio (m+1) 0
      simp [scores.eq_2] at l
      by_cases h : k=0
      · subst k
        have r := reflection (m+1) 1 ((0:Int)+↑(m+1))
        rw [neg 1 (m+1) _ (by simp),l] at r
        rw [neg (m+1) _ _ (by omega)]
        simp [point,words.eq_2] at r ⊢
        omega
      have z : point (m+1+1) 0 k = 0 := by
        simp [point,words.eq_2]
        split <;> split <;> omega
      rw [z,Nat.zero_mul,Nat.zero_add,enumerate,enumerate]
      generalize scores (m+1) 1 = xs
      induction xs with
      | nil => exact Nat.le_refl _
      | cons x xs j =>
        simp only [tally,List.filter_cons] at *
        split <;> split <;> simp_all <;> omega
    | succ n jh =>
      have a := ih (n+1) k
      have b := jh (k-↑(m+1+1))
      have c := mono m (n+1+1) (k+↑(m+1))
      rw [show k+↑(m+1)-1 = k+↑m by omega] at c
      rw [point_step,Nat.add_mul,Nat.mul_succ (point (m+1) (n+1) k) (m+1),
          words.eq_3 _ m (n+1),words.eq_3 (k+↑(m+1)) m (n+1),
          show k-↑(n+1)-1-↑(m+1) = k-↑(m+1+1)-↑n-1 by omega,
          show k+↑(m+1)-↑(m+1) = k by omega]
      rw [show k-↑(m+1+1)+↑(m+1) = k-1 by omega] at b
      have d := mono (m+1) (n+1) k
      unfold point at *
      omega

theorem bound (m n : Nat) (k : Int) :
    point (m+1) n k ≤ (scores (m+1) n).length / (n+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [← length_ratio, Nat.mul_right_comm]
  apply Nat.mul_le_mul_right
  have a := mark m n k
  change point (m+1) n k * (m+1) ≤ _
  have b : words m (n+1) (k+↑m) ≤ (scores m (n+1)).length := by
    rw [enumerate]; exact List.length_filter_le ..
  omega

#print axioms unsigned
#print axioms mass
#print axioms carry
#print axioms delta
#print axioms row
#print axioms bound
-- The length of scores a b is binomial(a+b,a) by Pascal's recurrence.
def ways (m n : Nat) := (scores m n).length
theorem pascal (m n : Nat) :
    ways (m+1) (n+1) = ways m (n+1) + ways (m+1) n := by
  simp [ways,scores.eq_3]

def fact : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*fact m

def stair : Nat → Nat
  | 0 => 0
  | m+1 => m + stair m

theorem stair_eq (m : Nat) : stair m = m*(m-1)/2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [stair,ih]
      simp only [Nat.add_sub_cancel,Nat.succ_mul,Nat.mul_succ]
      omega

theorem more (m a b : Nat) (h : a ≤ b) : ways m a ≤ ways m b := by
  cases m with
  | zero => simp [ways,scores]
  | succ m =>
    induction b with
    | zero => rw [show a = 0 by omega]; exact Nat.le_refl _
    | succ b ih =>
      by_cases e : a=b+1
      · rw [e]; exact Nat.le_refl _
      have := ih (by omega)
      rw [pascal]
      omega

-- An unordered prefix of strict positions, with factorially many
-- permutations, is bounded by a stars-and-bars count. Derive this from mark.
theorem prefix_bound (m n k : Nat) :
    words m n k * fact m ≤ ways m (k + stair m) := by
  induction m generalizing k n with
  | zero => simp [ways,words,scores,fact]
  | succ m ih =>
    have step (j : Nat) :
        point (m+1) n j * fact (m+1) ≤ ways m (j + stair (m+1)) := by
      have u := mark m n j
      have v := ih (n+1) (j+m)
      rw [Int.natCast_add] at v
      rw [fact,← Nat.mul_assoc,stair,← Nat.add_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) u)) v
    induction k with
    | zero =>
      have d := step 0
      rw [point,neg (m+1) n (↑(0:Nat)-1) (by simp),Nat.sub_zero] at d
      apply Nat.le_trans d
      generalize 0+stair (m+1) = r
      cases r with
      | zero => cases m <;> simp [ways,scores]
      | succ r => rw [pascal]; omega
    | succ k jh =>
      have d := step (k+1)
      have eq : words (m+1) n (↑(k+1 : Nat)) =
          point (m+1) n (↑(k+1 : Nat)) + words (m+1) n k := by
        have u := mono (m+1) n (↑(k+1 : Nat))
        unfold point
        rw [show (↑(k+1 : Nat) : Int)-1 = ↑k by omega] at u ⊢
        omega
      rw [eq,Nat.add_mul,Nat.add_right_comm k 1,pascal]
      rw [Nat.add_right_comm k 1] at d
      exact Nat.add_le_add d jh

theorem local_bound (m n k limit : Nat) (h : k ≤ limit) :
    point (m+1) n k * fact (m+1) ≤ ways m (limit + stair (m+1)) := by
  have u := mark m n k
  have v := prefix_bound m (n+1) (k+m)
  rw [Int.natCast_add] at v
  rw [fact,← Nat.mul_assoc,stair]
  exact Nat.le_trans (Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_right _ _) u)) v) (more _ _ _ (by omega))

-- Generic free-domain bound. Group by all choices other than one
-- distinguished coordinate. Its strictly spaced values allow ≤1 match.
def multiplicity (scores : List Int) (t : Int) :=
  (scores.filter (fun s => decide (s=t))).length

theorem singles (xs : List Int) (h : xs.Nodup) (t : Int) :
    multiplicity xs t ≤ 1 := by
  have sub : (xs.filter fun s => decide (s=t)).Nodup := h.sublist List.filter_sublist
  have all : ∀ y ∈ (xs.filter fun s => decide (s=t)), y=t := by simp
  unfold multiplicity
  generalize xs.filter (fun s => decide (s=t)) = ys at *
  match ys with
  | [] => simp
  | [y] => simp
  | y::z::ys =>
    simp only [List.nodup_cons] at sub
    exact False.elim (sub.1 (by simp [all y (by simp), all z (by simp)]))

theorem free (groups : List (List Int)) (h : ∀ g ∈ groups, g.Nodup) (t : Int) :
    multiplicity groups.flatten t ≤ groups.length := by
  induction groups with
  | nil => simp [multiplicity]
  | cons x xs ih =>
    have p := singles x (h x (by simp)) t
    have q := ih (fun g hg => h g (by simp [hg]))
    simp only [multiplicity,List.flatten_cons,List.filter_append,List.length_append,
               List.length_cons] at p q ⊢
    omega

-- Fold the actual carry rule. Its value is the sum of decoded increments,
-- even on a failed speculative run.
def scan (start : UInt64) : List Nat → Nat
  | [] => start.toNat
  | d::ds =>
    let next := start + low d
    (if next < start then B else 0) + scan next ds

theorem scan_eq (start : UInt64) (ds : List Nat) :
    scan start ds = start.toNat + (ds.map fun n => (low n).toNat).sum := by
  induction ds generalizing start with
  | nil => simp [scan]
  | cons d ds ih =>
    have h := carry start (start + low d)
    rw [UInt64.add_comm start (low d),UInt64.add_sub_cancel,UInt64.add_comm (low d) start] at h
    simp only [scan,List.map_cons,List.sum_cons,ih]
    omega

theorem lift_checked (ds : List Nat) (h : scan 0 ds = ds.sum) :
    ds.map (fun x => (low x).toNat) = ds := by
  apply mass
  simpa [scan_eq] using h

theorem lift_static (ds : List Nat) (small : ∀ x ∈ ds, x < B) :
    scan 0 ds = ds.sum := by
  have eq : ds.map (fun x => (low x).toNat) = ds := by
    induction ds with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,recover _ (small x (by simp)),ih (fun y h => small y (by simp [h]))]
  rw [scan_eq,eq]
  simp

#print axioms local_bound
#print axioms stair_eq
#print axioms free
#print axioms lift_static
#print axioms lift_checked
-- Balance for independent finite ranges, grouping a choice by its offset.
-- The cumulative row before this choice is any function of an integer cap.
def line (f : Int → Nat) (w : Int) : Nat → Int → Nat
  | 0, _ => 0
  | n+1, k => f k + line f w n (k-w)

theorem slide (f : Int → Nat) (w : Int) (n : Nat) (k : Int) :
    line f w n k + f (k-↑n*w) = f k + line f w n (k-w) := by
  induction n generalizing k with
  | zero => simp [line]
  | succ n ih =>
    simp only [line,Int.natCast_succ,Int.add_mul,Int.one_mul]
    rw [show k-(↑n*w+w) = k-w-↑n*w by omega]
    have h := ih (k-w)
    omega

theorem slide_word (f : Int → Nat) (w : Int) (n : Nat) (k : Int) :
    low (f k) + low (line f w n (k-w)) - low (f (k-↑n*w)) = low (line f w n k) := by
  rw [← UInt64.ofNat_add,← slide,UInt64.ofNat_add,UInt64.add_sub_cancel]

-- Tiny rank formulas before the native planner.
theorem one (n k : Nat) (h : k ≤ n) : words 1 n k = k+1 := by
  induction n generalizing k with
  | zero => simp [words,show k=0 by omega]
  | succ n ih =>
    rw [words.eq_3,words.eq_1,ite_eq_left (by omega)]
    cases k with
    | zero => rw [neg 1 _ _ (by omega)]
    | succ k =>
      rw [show (↑(k+1 : Nat) : Int)-↑(0+1 : Nat) = ↑k by omega,ih _ (by omega)]
      omega

theorem two (n k : Nat) (h : k ≤ n) :
    words 2 n k = (k/2+1)*((k+1)/2+1) := by
  induction n generalizing k with
  | zero => simp [words,show k=0 by omega]
  | succ n ih =>
    rw [words.eq_3,one _ _ h]
    match k with
    | 0 => rw [neg 2 _ _ (by omega)]
    | 1 => rw [neg 2 _ _ (by omega)]
    | k+2 =>
      rw [show (↑(k+2 : Nat) : Int)-↑(1+1 : Nat) = ↑k by omega,ih _ (by omega),
          show (k+2)/2=k/2+1 by omega,show (k+2+1)/2=(k+1)/2+1 by omega,
          Nat.mul_succ (k/2+1+1),Nat.succ_mul (k/2+1)]
      omega

-- Mirrored half check. Prefix and reflected prefix are disjoint as lists
-- of bins even if their values coincide. Their deficits cannot cancel.
def residues (ds : List Nat) := ds.map fun x => (low x).toNat
theorem mirror (left right : List Nat)
    (h : scan 0 left + scan 0 right = left.sum + right.sum) :
    residues left = left ∧ residues right = right := by
  have le (ds : List Nat) : scan 0 ds ≤ ds.sum := by
    rw [scan_eq]
    simp only [UInt64.toNat_zero,Nat.zero_add]
    induction ds with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,low,UInt64.toNat_ofNat']
      exact Nat.add_le_add (Nat.mod_le ..) ih
  have a := le left
  have b := le right
  exact ⟨lift_checked _ (by omega), lift_checked _ (by omega)⟩

-- A union bin is a subcollection of the Cartesian product. Arithmetic
-- inference uses row totals, regardless of the intermediate expansion.
def weights : List (List Nat) → List Nat
  | [] => [1]
  | row::rows => row.flatMap fun w => (weights rows).map (w*·)

theorem weight_sum (rows : List (List Nat)) :
    (weights rows).sum = (rows.map List.sum).prod := by
  induction rows with
  | nil => simp [weights]
  | cons row rows ih =>
    have scale (w : Nat) (xs : List Nat) :
        (xs.map (w*·)).sum = w*xs.sum := by
      induction xs with
      | nil => simp
      | cons x xs j => simp [j,Nat.mul_add]
    induction row with
    | nil => simp [weights]
    | cons w ws j =>
      simp only [weights,List.flatMap_cons,List.sum_append,scale,List.map_cons,
        List.prod_cons,List.sum_cons,Nat.add_mul,ih] at *
      omega

theorem bin (rows : List (List Nat)) (xs : List Nat) (sub : xs.Sublist (weights rows))
    (fit : (rows.map List.sum).prod < B) : (low xs.sum).toNat = xs.sum := by
  apply recover
  rw [← weight_sum] at fit
  apply Nat.lt_of_le_of_lt _ fit
  generalize weights rows = ys at *
  clear fit
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp; omega
  | cons_cons _ _ ih => simp; omega

#print axioms slide_word
#print axioms one
#print axioms two
#print axioms mirror
#print axioms bin

-- Compute only m factors, not all m*n entries of the rank recurrence.
def falling : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, n => (n+1)*falling m (n+1)

theorem fast (m n : Nat) : ways m n * fact m = falling m n := by
  induction m generalizing n with
  | zero => simp [ways,scores,fact,falling]
  | succ m ih =>
    have l : ways m (n+1) * (n+1) = ways (m+1) n * (m+1) := length_ratio m n
    rw [fact, ← Nat.mul_assoc, ← l, falling, Nat.mul_comm (ways m (n+1)),
        Nat.mul_assoc, ih]

theorem positive (m : Nat) : 0 < fact m := by
  induction m with
  | zero => decide
  | succ m ih => rw [fact]; exact Nat.mul_pos (by omega) ih

theorem fast_eq (m n : Nat) : ways m n = falling m n / fact m := by
  rw [← fast, Nat.mul_div_cancel _ (positive m)]

theorem static_fit (m n : Nat) (k : Int)
    (small : falling (m+1) n / fact (m+1) / (n+1) < B) :
    point (m+1) n k < B := by
  apply Nat.lt_of_le_of_lt (bound m n k)
  change ways (m+1) n / (n+1) < B
  rw [fast_eq]
  exact small

theorem tail_fit (m n k limit : Nat) (h : k ≤ limit)
    (small : falling m (limit+stair (m+1)) / fact m / fact (m+1) < B) :
    point (m+1) n k < B := by
  apply Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le (positive (m+1))).mpr
     (local_bound m n k limit h))
  rw [fast_eq]
  exact small

theorem rank2500 (k : Int) : point (7+1) 2500 k < B :=
  static_fit 7 2500 k (by decide +kernel)

theorem rank17000 (k : Int) : point (5+1) 17000 k < B :=
  static_fit 5 17000 k (by decide +kernel)

theorem tail3000 (k : Nat) (h : k ≤ 6000) : point (7+1) 3000 k < B :=
  tail_fit 7 3000 k 6000 h (by decide +kernel)

theorem window257 :
    ([9,25,49,121,169,289,529,961] : List Nat).prod < B ∧
    ([6,20,42,110,156,272,506,930] : List Nat).prod < B := by decide +kernel

#print axioms fast_eq
#print axioms rank2500
#print axioms rank17000
#print axioms tail3000
#print axioms window257

-- Moment lowering. One descending row of the triangular update computes
-- b_i = a_i - b_{i+1}. Emit b_0 and recur on the tail of b.
def poly (x : Int) : List Int → Int
  | [] => 0
  | a::as => a + x * poly x as

def back : List Int → List Int
  | [] => []
  | a::as => let bs := back as; (a-bs.headD 0)::bs

theorem back_size (as : List Int) : (back as).length = as.length := by
  induction as <;> simp_all [back]

theorem row_eval (x : Int) (as : List Int) :
    poly x as = (back as).headD 0 + (1+x)*poly x (back as).tail := by
  induction as with
  | nil => simp [back,poly,List.headD]
  | cons a as ih =>
    rw [poly,ih,back]
    cases back as with
    | nil => simp [List.headD,poly]
    | cons b bs =>
      simp only [List.headD,List.tail_cons,poly]
      simp only [Int.add_mul,Int.mul_add,Int.one_mul]
      omega

def translate : List Int → List Int
  | [] => []
  | a::as => (a-(back as).headD 0)::translate (back as)
termination_by as => as.length
decreasing_by simp [back_size]

theorem shifted (x : Int) (as : List Int) :
    poly x (translate as) = poly (x-1) as := by
  induction as using translate.induct with
  | case1 => simp [translate,poly]
  | case2 a as ih =>
    rw [translate,poly,ih,row_eval (x-1) (a::as),back]
    simp [show 1+(x-1) = x by omega]

#print axioms shifted
end WordCount
