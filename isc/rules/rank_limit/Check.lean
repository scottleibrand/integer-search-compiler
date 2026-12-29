-- Choose the same bounded count oracle as the worker. In particular a
-- proposal on a large periodic job must never allocate a prefix through k.
private def proposalValue (r : Request) (k : Nat) : Nat → Nat :=
  if usePeriod r then periodicValue r else
    let data := RankSDK.prepare (shape r (k+1)).1 (k+1)
    fun i => data[i]?.getD 0

def check (r : Request) (proposal : Int) : Option Int := do
  if !guard r || proposal < 0 || proposal > arg r 2 then none else
    let k := proposal.toNat
    if accepts r (proposalValue r k) k then some proposal else none

theorem check_sound (r : Request) (proposal result : Int) (ok : check r proposal = some result) :
    result = reference r := by
  unfold check at ok
  split at ok
  · contradiction
  rename_i bounds
  simp only [Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq, not_or] at bounds
  have h : guard r = true := by simp_all
  dsimp only at ok
  split at ok
  · rename_i accepted
    rw [← Option.some.inj ok, ← Int.toNat_of_nonneg (by omega : 0 ≤ proposal)]
    apply accepts_ok r h _ _ _ accepted
    intro i hi
    unfold proposalValue
    split
    · exact periodic_ok r i
    · exact read_ok r _ _ i (Nat.le_refl _) (by omega)
  · contradiction
