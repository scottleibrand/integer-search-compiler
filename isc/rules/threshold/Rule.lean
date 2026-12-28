def guard (r : Request) := decide (0 < arg r 1)

def bound (a b k : Int) := ((k-b-1) / a + 1).toNat

def fast (r : Request) :=
  min (arg r 0) (bound (arg r 1) (arg r 2) (arg r 3) : Int)

theorem first (n a b k : Int) (ha : 0 < a) :
    min n (bound a b k : Int) =
      (((List.range n.toNat).find? (hit a b k)).map Int.ofNat).getD n := by
  let d := bound a b k
  have exactHit (i : Nat) : hit a b k i = true ↔ d ≤ i := by
    simp only [hit, decide_eq_true_eq]
    unfold d bound
    have lo := Int.ediv_mul_le (k-b-1) (by omega : a ≠ 0)
    have hi := Int.lt_ediv_add_one_mul_self (k-b-1) ha
    rw [Int.mul_comm a]
    constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      have hl := Int.mul_le_mul_of_nonneg_right
        (show (i : Int) ≤ (k-b-1) / a by omega) (by omega : 0 ≤ a)
      omega
    · intro h
      have hh := Int.mul_le_mul_of_nonneg_right
        (show (k-b-1) / a + 1 ≤ (i : Int) by omega) (by omega : 0 ≤ a)
      omega
  have skip (l : Nat) (h : l ≤ d) : (List.range l).find? (hit a b k) = none := by
    simp only [List.find?_eq_none, List.mem_range, exactHit]
    omega
  change min n (d : Int) = _
  by_cases h : d < n.toNat
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ n.toNat by omega)
    rw [ht, List.range_add, List.find?_append, List.range_succ, List.find?_append,
        skip d (by omega)]
    simp [(exactHit d).mpr (by omega), Int.min_eq_right (by omega : (d : Int) ≤ n)]
  · rw [skip _ (by omega), Int.min_eq_left (by omega)]
    rfl

theorem correct (r : Request) (h : guard r = true) : fast r = reference r :=
  first _ _ _ _ (of_decide_eq_true h)
