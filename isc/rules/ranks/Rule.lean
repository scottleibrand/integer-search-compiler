open RankTail

def guard (r : Request) :=
  let m := arg r 0
  let n := arg r 1
  let k := arg r 2
  decide (0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ k ∧ (min (min m n) k + 1)*(k+1) ≤ 2000000)

def fast (r : Request) : Int :=
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  let k := (arg r 2).toNat
  ((table (min (min m n) k) (max m n) (k+1))[k]?.getD 0 : Nat)

theorem correct (r : Request) (h : guard r = true) : fast r = reference r := by
  simp only [guard, decide_eq_true_eq] at h
  unfold fast reference
  simp only [prefixOK _ _ _ _ (Nat.lt_succ_self _), Option.getD_some, certified,
    enumerated, enumerate, Int.toNat_of_nonneg h.2.2.1]
