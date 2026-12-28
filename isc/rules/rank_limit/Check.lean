-- A crossing certificate uses a bounded prefix through the proposed index.
-- No state, counts or ordering facts are taken from the proposer.
private theorem cut (p : Nat → Bool)
    (mono : ∀ i j, i ≤ j → p i = true → p j = true) (s : Nat) :
    Bridge.Cuts p s (((List.range s).find? p).getD s) := by
  induction s with
  | zero => simp [Bridge.Cuts]
  | succ s ih =>
    rw [List.range_succ, List.find?_append]
    cases e : (List.range s).find? p with
    | none =>
      have miss := List.find?_eq_none.mp e
      simp only [List.mem_range] at miss
      cases h : p s <;> simp [Bridge.Cuts, h] <;>
        intro j hj <;> by_cases lt : j < s
      all_goals first | simp [miss j lt]; omega | subst_vars; have : j = s := by omega
      all_goals subst j; simp [h]
    | some t =>
      rw [e] at ih
      change Bridge.Cuts p s t at ih
      change Bridge.Cuts p (s+1) t
      have hit := List.find?_some e
      obtain ⟨ht, hp⟩ := ih
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases lt : i < s
      · exact hp i lt
      · have : t ≤ i := by omega
        simp [this, mono _ _ this hit]

private theorem monotoneRaw (m n i j : Nat) (h : i ≤ j) :
    raw m n i ≤ raw m n j := by
  unfold raw
  induction picks m n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> try simp only [List.length_cons]
    all_goals omega

def check (r : Request) (proposal : Int) : Option Int := do
  if !guard r || proposal < 0 || proposal > arg r 2 then none else
    let a := (arg r 0).toNat
    let b := (arg r 1).toNat
    let stop := (arg r 2).toNat
    let k := proposal.toNat
    let data := table (min a b) (max a b) (k+1)
    let hit := fun i => decide (arg r 3 < ((data[i]?.getD 0 : Nat) : Int))
    if Bridge.accepts hit stop k then some proposal else none

theorem check_sound (r : Request) (proposal result : Int) (ok : check r proposal = some result) :
    result = reference r := by
  let a := (arg r 0).toNat
  let b := (arg r 1).toNat
  let s := (arg r 2).toNat
  let k := proposal.toNat
  let data := table (min a b) (max a b) (k+1)
  let p := fun i : Nat => decide (arg r 3 < (raw a b i : Int))
  let q := fun i : Nat => decide (arg r 3 < ((data[i]?.getD 0 : Nat) : Int))
  have mono (i j : Nat) (h : i ≤ j) : p i = true → p j = true := by
    have := monotoneRaw a b i j h
    simp only [p, decide_eq_true_eq]
    omega
  have agree (i : Nat) (h : i ≤ k) : q i = p i := by
    have eq : words (min a b) (max a b) i = words a b i := by
      by_cases h : a ≤ b
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]
      · rw [Nat.min_eq_right (by omega : b ≤ a), Nat.max_eq_left (by omega : b ≤ a), swap]
    simp only [q, p, data, prefixOK _ _ _ i (by omega : i < k+1), Option.getD_some,
      count_correct, eq, enumerated]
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
