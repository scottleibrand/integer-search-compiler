def demand (r : Request) := RankSDK.sharedShape r ((arg r 2).toNat + 1)
abbrev prepare := RankSDK.prepare
def consume (r : Request) (data : Array Nat) : Int :=
  readShared r ((arg r 2).toNat + 1) data (arg r 2).toNat

theorem consume_ok (r : Request) (h : guard r = true) (w : Nat) (hw : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r := by
  rw [correct r h]
  have hk : 0 ≤ arg r 2 := by simp only [guard, decide_eq_true_eq] at h; exact h.2.2.1
  unfold consume demand prepare reference
  rw [shared_ok r ((arg r 2).toNat + 1) w (arg r 2).toNat hw (Nat.lt_succ_self _), Int.toNat_of_nonneg hk]
