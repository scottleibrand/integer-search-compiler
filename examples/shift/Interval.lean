namespace ShiftCI

-- Product of m consecutive factors after n. Avoid enumerating assignments
-- when calculating the number of ways to place the first group.
def rising : Nat → Nat → Nat
  | 0, _ => 1
  | m+1, n => (n+m+1) * rising m n

theorem first_factor (m n : Nat) :
    rising (m+1) n = (n+1) * rising m (n+1) := by
  induction m with
  | zero => simp [rising]
  | succ m ih =>
    rw [rising, ih, rising.eq_2 (n+1) m]
    rw [show n + (m+1) + 1 = n+1+m+1 by omega, Nat.mul_left_comm]

theorem cardinality (m n : Nat) :
    (picks m n).length * rising m 0 = rising m n := by
  induction m generalizing n with
  | zero => simp [picks, rising]
  | succ m ih =>
    induction n with
    | zero =>
      have len : ∀ i, (picks i 0).length = 1 := by
        intro i
        induction i with
        | zero => simp [picks]
        | succ i prev => simp [picks, prev]
      rw [len, Nat.one_mul]
    | succ n prev =>
      rw [picks.eq_3, List.length_append, List.length_map, List.length_map,
          Nat.add_mul, prev, first_factor m n, rising.eq_2 0 m,
          Nat.zero_add, Nat.mul_left_comm, ih, ← Nat.add_mul,
          rising.eq_2 (n+1) m, show m+1+(n+1) = n+1+m+1 by omega]

def ways (m n : Nat) := rising m n / rising m 0

theorem ways_ok (m n : Nat) : ways m n = (picks m n).length := by
  have h : 0 < rising m 0 := by
    induction m with
    | zero => decide
    | succ m ih => exact Nat.mul_pos (Nat.succ_pos _) ih
  unfold ways
  rw [← cardinality m n, Nat.mul_div_cancel _ h]

-- Integer measurements in a common fixed unit. An unbounded interval is
-- represented by none. The application supplies the no-tie model.
def differences (x y : List Int) :=
  x.flatMap fun a => y.map fun b => a - b

theorem size (x y : List Int) : (differences x y).length = x.length * y.length := by
  unfold differences
  induction x with
  | nil => simp
  | cons a x ih => simp [ih, Nat.succ_mul, Nat.add_comm]

def ordered (x y : List Int) :=
  (differences x y).mergeSort (fun a b => decide (a ≤ b))

theorem order_spec (x y : List Int) :
    (ordered x y).Perm (differences x y) ∧
    (ordered x y).Pairwise (· ≤ ·) := by
  constructor
  · exact List.mergeSort_perm _ _
  · unfold ordered
    have h := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (fun a b c h g => by simp at *; omega) (fun a b => by simp; omega) (differences x y)
    simpa using h

def ends (x y : List Int) (k : Nat) : Option (Int × Int) :=
  if k = 0 then none else
    let ds := (ordered x y).toArray
    (ds[k-1]?).bind fun lo => (ds[ds.size-k]?).map fun hi => (lo, hi)

theorem indices (x y : List Int) (k : Nat) (lo : 0 < k) (hi : k ≤ x.length*y.length) :
    ends x y k = some ((ordered x y)[k-1]?.getD 0,
                       (ordered x y)[x.length*y.length-k]?.getD 0) := by
  have len : (ordered x y).length = x.length*y.length :=
    (order_spec x y).1.length_eq.trans (size x y)
  simp only [ends, ite_eq_right (by omega : k ≠ 0), List.size_toArray, List.getElem?_toArray, len]
  rw [List.getElem?_eq_getElem (by omega : k-1 < (ordered x y).length),
      List.getElem?_eq_getElem (by omega : x.length*y.length-k < (ordered x y).length)]
  rfl

-- The whole certified computation, from samples and tail divisor to endpoints.
abbrev Solver := Nat → List (Nat × Nat) → List Nat

def job (m d : Nat) (y : List Int) := (y.length, ways m y.length / d)

def intervals (run : Solver) (x : List Int) (ys : List (List Int)) (d : Nat) :=
  List.zipWith (fun y k => ends x y k) ys (run x.length (ys.map (job x.length d)))

def brute (x y : List Int) (d : Nat) :=
  ends x y (trimRank x.length y.length ((picks x.length y.length).length / d))

theorem intervals_ok (run : Solver) (cert : ∀ m js, run m js = target m js)
    (x : List Int) (ys : List (List Int)) (d : Nat) :
    intervals run x ys d = ys.map (fun y => brute x y d) := by
  unfold intervals
  rw [cert]
  unfold target
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih]
    simp [job, ways_ok, brute]

end ShiftCI
#print axioms ShiftCI.intervals_ok
#print axioms ShiftCI.indices
namespace ShiftCI

theorem increasing (m n : Nat) (i j : Nat) (h : i ≤ j) :
    raw m n i ≤ raw m n j := by
  unfold raw
  induction picks m n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> try simp only [List.length_cons]
    all_goals omega

-- Strict crossing agrees with exact rational tail comparison at every rank.
-- In particular equality spends the allowed mass and belongs to the lower side.
theorem crossing (m n d : Nat) (hd : 0 < d) (i : Nat) (hi : i ≤ m*n) :
    i < trimRank m n (ways m n / d) ↔ raw m n i * d ≤ (picks m n).length := by
  rw [← ways_ok, ← Nat.le_div_iff_mul_le hd]
  let p := fun k : Nat => decide (ways m n / d < raw m n k)
  have key (stop : Nat) : ∀ j < stop,
      j < ((List.range stop).find? p).getD stop ↔ p j = false := by
    induction stop with
    | zero => simp
    | succ s ih =>
      rw [List.range_succ, List.find?_append]
      intro j hj
      cases hit : (List.range s).find? p with
      | none =>
        have none := List.find?_eq_none.mp hit
        by_cases h : j < s
        · have hj' := none j (List.mem_range.mpr h)
          cases he : p s <;> simp [he, h, hj', hj]
        · have : j = s := by omega
          subst j
          cases he : p s <;> simp [he]
      | some v =>
        rw [hit] at ih
        have hv : v < s := List.mem_range.mp (List.mem_of_find?_eq_some hit)
        by_cases h : j < s
        · simpa using ih j h
        · have prev := List.find?_some hit
          have here := increasing m n v j (by omega)
          simp [p] at prev ⊢
          omega
  simpa [trimRank, p] using key (m*n+1) i (by omega)

end ShiftCI
#print axioms ShiftCI.crossing
