-- The shift corrections for one cap. A second cap violation would need
-- at least (n+1)+(n+2) points of score. Scores are allowed to be negative.
def shifts (f : Int → Nat) (d : Int) : Nat → Nat
  | 0 => 0
  | m+1 => shifts f d m + f (d-↑(m+1))

theorem shift_window (f : Int → Nat) (d : Int) (m : Nat) :
    shifts f d m + f (d-1-↑m) = f (d-1) + shifts f (d-1) m := by
  induction m with
  | zero => simp [shifts]
  | succ m ih =>
    rw [shifts, shifts, show d-↑(m+1) = d-1-↑m by omega]
    omega

theorem enough (m n w : Nat) (d : Int) (hn : d ≤ n) (hw : d ≤ w) :
    words m n d = words m w d := by
  by_cases negd : d < 0
  · rw [neg _ _ _ negd, neg _ _ _ negd]
  let i := d.toNat
  have e : d = ↑i := by omega
  rw [e, ← clipBoth m n i, ← clipBoth m w i, Nat.min_eq_right (by omega : i ≤ n),
    Nat.min_eq_right (by omega : i ≤ w)]

theorem correction (m n w k : Nat) (hw : k ≤ w) (hk : k ≤ 2*n+2) :
    words m n k + shifts (words m w) (↑k-↑n) m = words m w k := by
  by_cases h : k ≤ n
  · have zero (i : Nat) : shifts (words m w) (↑k-↑n) i = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [shifts, ih, neg _ _ _ (by omega), Nat.add_zero]
    rw [zero, Nat.add_zero, enough m n w _ (by omega) (by omega)]
  cases m with
  | zero => simp [words, shifts]
  | succ m =>
    have ih := correction (m+1) (n+1) w k hw (by omega)
    rw [last, enough m (n+1) w _ (by omega) (by omega)] at ih
    let d : Int := ↑k-↑n
    have move := shift_window (words (m+1) w) d (m+1)
    have step' := balance m w (d-1)
    rw [neg m w _ (by omega)] at step'
    rw [show (↑k: Int) - ↑(n+1) = d-1 by omega] at ih
    change words (m+1) n k + shifts (words (m+1) w) d (m+1) = _
    omega
termination_by k-n
decreasing_by omega

def adjusted (data : Array Nat) (m n k : Nat) : Nat :=
  let f := fun j : Int => if j < 0 then 0 else data[j.toNat]?.getD 0
  data[k]?.getD 0 - shifts f (↑k-↑n) m

theorem adjust_ok (m n w k : Nat) (hw : k ≤ w) (hk : k ≤ 2*n+2) :
    adjusted (table m w (w+1)) m n k = words m n k := by
  let f := fun j : Int => if j < 0 then 0 else (table m w (w+1))[j.toNat]?.getD 0
  have eq (j : Int) (hj : j ≤ k) : f j = words m w j := by
    unfold f
    split
    · rw [neg _ _ _ (by omega)]
    · rw [prefixOK _ _ _ _ (by omega), Option.getD_some, count_correct,
        Int.toNat_of_nonneg (by omega)]
  have same (i : Nat) : shifts f (↑k-↑n) i = shifts (words m w) (↑k-↑n) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [shifts, shifts, ih, eq _ (by omega)]
  change (table m w (w+1))[k]?.getD 0 - shifts f (↑k-↑n) m = _
  rw [prefixOK _ _ _ _ (by omega), Option.getD_some, count_correct, same]
  have := correction m n w k hw hk
  omega
