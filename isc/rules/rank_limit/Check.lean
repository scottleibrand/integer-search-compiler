-- A crossing certificate uses a bounded prefix through the proposed index.
-- No state, counts or ordering facts are taken from the proposer.
def check (r : Request) (proposal : Int) : Option Int := do
  if !guard r || proposal < 0 || proposal > arg r 2 then none else
    let stop := (arg r 2).toNat
    let k := proposal.toNat
    let data := RankSDK.prepare (shape r (k+1)).1 (k+1)
    let hit := fun i => decide (arg r 3 < ((data[i]?.getD 0 : Nat) : Int))
    if Bridge.accepts hit stop k then some proposal else none

theorem check_sound (r : Request) (proposal result : Int) (ok : check r proposal = some result) :
    result = reference r := by
  let a := (arg r 0).toNat
  let b := (arg r 1).toNat
  let s := (arg r 2).toNat
  let k := proposal.toNat
  let data := RankSDK.prepare (shape r (k+1)).1 (k+1)
  let p := fun i : Nat => decide (arg r 3 < (raw a b i : Int))
  let q := fun i : Nat => decide (arg r 3 < ((data[i]?.getD 0 : Nat) : Int))
  have mono (i j : Nat) (h : i ≤ j) : p i = true → p j = true := by
    have := monotoneRaw a b i j h
    simp only [p, decide_eq_true_eq]
    omega
  have agree (i : Nat) (h : i ≤ k) : q i = p i := by
    simp only [q, p, data, read_ok r (k+1) (k+1) i (Nat.le_refl _) (by omega), a, b]
  unfold check at ok
  split at ok
  · contradiction
  rename_i bounds
  change (if Bridge.accepts q s k then some proposal else none) = some result at ok
  split at ok
  · rename_i accepted
    change Bridge.accepts q s k = true at accepted
    unfold Bridge.accepts at accepted
    rw [agree k (by omega), agree (k-1) (by omega)] at accepted
    have ans := Bridge.checked (cut p mono s) (k := k) accepted
    have e := Option.some.inj ok
    have nonneg : 0 ≤ proposal := by
      simp only [Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq, not_or] at bounds
      omega
    have stop : 0 ≤ arg r 2 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true, decide_eq_true_eq, not_or] at bounds
      omega
    change result = (((List.range s).find? p).map Int.ofNat).getD (arg r 2)
    cases h : (List.range s).find? p <;> rw [h] at ans <;>
      simp only [Option.getD_some, Option.getD_none, Option.map_some, Option.map_none, Int.ofNat_eq_natCast, k, s] at * <;> omega
  · contradiction
