open RankTail

def guard (r : Request) :=
  let m := arg r 0
  let n := arg r 1
  let stop := arg r 2
  decide (0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ stop ∧ (min m n + 1)*stop ≤ 2000000)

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

-- Bisection matters when many budgets read the same prefix.
def bisect (hit : Nat → Bool) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if hit mid then bisect hit lo mid else bisect hit (mid+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem bisect_cut (hit : Nat → Bool) (lo hi k : Nat) (left : lo ≤ k) (right : k ≤ hi)
    (spec : ∀ i, lo ≤ i → i < hi → (hit i = true ↔ k ≤ i)) : bisect hit lo hi = k := by
  rw [bisect]
  split
  · let mid := (lo+hi)/2
    have rule := spec mid (by omega) (by omega)
    dsimp only
    split
    · rename_i yes
      exact bisect_cut hit lo mid k left (rule.mp yes)
        (fun i l _ => spec i l (by omega))
    · rename_i no
      have lt : mid < k := Nat.lt_of_not_ge (fun h => no (rule.mpr h))
      exact bisect_cut hit (mid+1) hi k lt right (fun i _ h => spec i (by omega) h)
  · omega
termination_by hi-lo
decreasing_by all_goals omega

def lookup (r : Request) (value : Nat → Nat) : Int :=
  bisect (fun i => decide (arg r 3 < (value i : Int))) 0 (arg r 2).toNat

theorem lookup_ok (r : Request) (h : guard r = true) (value : Nat → Nat)
    (agree : ∀ i < (arg r 2).toNat, value i = raw (arg r 0).toNat (arg r 1).toNat i) :
    lookup r value = reference r := by
  let a := (arg r 0).toNat
  let b := (arg r 1).toNat
  let stop := (arg r 2).toNat
  let p := fun i : Nat => decide (arg r 3 < (raw a b i : Int))
  have mono (i j : Nat) (le : i ≤ j) : p i = true → p j = true := by
    have := monotoneRaw a b i j le
    simp only [p, decide_eq_true_eq]
    omega
  obtain ⟨bound, spec⟩ := cut p mono stop
  unfold lookup
  rw [bisect_cut _ 0 stop _ (Nat.zero_le _) bound (by
    intro i _ hi
    simp only [agree i hi]
    exact spec i hi)]
  have pos : 0 ≤ arg r 2 := by simp only [guard, decide_eq_true_eq] at h; exact h.2.2.1
  change (↑(((List.range stop).find? p).getD stop) : Int) =
    (((List.range stop).find? p).map Int.ofNat).getD (arg r 2)
  cases (List.range stop).find? p <;> simp [stop, Int.toNat_of_nonneg pos]

def fast (r : Request) : Int :=
  let len := (arg r 2).toNat
  let data := RankSDK.prepare (shape r len).1 len
  lookup r fun i => data[i]?.getD 0

theorem correct (r : Request) (h : guard r = true) : fast r = reference r :=
  lookup_ok r h _ fun i hi => read_ok r _ _ i (Nat.le_refl _) hi
