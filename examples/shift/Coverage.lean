namespace ShiftCI
open RankTail

theorem multiplicity (m n : Nat) : (scores m n).length = (picks m n).length := by
  induction m generalizing n with
  | zero => simp [scores, picks]
  | succ m ih =>
    induction n with
    | zero =>
      rw [picks.eq_2, List.length_map, ← ih]; cases m <;> simp [scores]
    | succ n jh => rw [scores.eq_3, picks.eq_3, List.length_append,
        List.length_append, List.length_map, List.length_map, List.length_map, ih, jh]

theorem symmetry (m n : Nat) (i : Int) :
    raw m n i + raw m n (↑m*↑n-i-1) = ways m n := by
  rw [enumerated, enumerated, swap m n (↑m*↑n-i-1), reflection, multiplicity, ways_ok]

theorem nonempty (m n : Nat) : 0 < ways m n := by
  rw [ways_ok]
  induction m generalizing n with
  | zero => simp [picks]
  | succ m ih =>
    cases n with
    | zero => simp [picks, ih]
    | succ n => simpa [picks] using Nat.add_pos_left (ih (n+1)) ((picks (m+1) n).length)

-- A divisor > 2 places the boundary at or below the midpoint, so
-- the two tails are disjoint and the endpoints have valid ordered indices.
theorem middle (m n d : Nat) (hd : 3 ≤ d) :
    trimRank m n (ways m n / d) ≤ m*n/2 := by
  let a := m*n/2
  have high : ways m n ≤ raw m n a + raw m n a := by
    have e := symmetry m n a
    have q : raw m n (↑m*↑n-↑a-1) ≤ raw m n a := by
      by_cases h : 0 ≤ ↑m*↑n-(↑a : Int)-1
      · let b := (↑m*↑n-(↑a : Int)-1).toNat
        have t : b ≤ a := by unfold b a; rw [← Int.natCast_mul]; omega
        have u := increasing m n b a t
        simpa only [b, Int.toNat_of_nonneg h] using u
      · rw [enumerated, neg _ _ _ (by omega)]
        omega
    omega
  apply Nat.le_of_not_gt
  intro bad
  have e := (crossing m n d (by omega) a (by unfold a; omega)).mp bad
  rw [← ways_ok] at e
  have f := Nat.mul_le_mul_left (raw m n a) hd
  rw [Nat.mul_comm _ 3] at f
  have := nonempty m n
  omega

-- Count both strict rejection tails under the uniform rank-assignment model.
theorem tails (m n d : Nat) (hd : 3 ≤ d) :
    let r := trimRank m n (ways m n / d)
    let lower := raw m n ((r : Int)-1)
    let upper := ways m n - raw m n (↑m*↑n-↑r)
    lower = upper ∧ (lower + upper)*d ≤ 2 * ways m n := by
  intro r lower upper
  have sym := symmetry m n (↑r-1)
  rw [show (↑m*↑n-(↑r-1)-1 : Int) = ↑m*↑n-↑r by omega] at sym
  have eq : lower = upper := by unfold lower upper; omega
  have bound : lower * d ≤ ways m n := by
    unfold lower
    by_cases h : r = 0
    · rw [h, enumerated, neg _ _ _ (by omega), Nat.zero_mul]
      omega
    have hr : r ≤ m*n/2 := middle m n d hd
    have e := (crossing m n d (by omega) (r-1) (by omega)).mp (by change r-1 < r; omega)
    rwa [ways_ok m n, show (↑r-1 : Int) = ↑(r-1 : Nat) by omega]
  exact ⟨eq, by rw [← eq, Nat.add_mul]; omega⟩

end ShiftCI
#print axioms ShiftCI.middle
#print axioms ShiftCI.tails
