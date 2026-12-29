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

private theorem lookup_hit_ok (r : Request) (h : guard r = true) (value : Nat → Nat)
    (agree : ∀ i < (arg r 2).toNat, (arg r 3 < (value i : Int) ↔
        arg r 3 < (raw (arg r 0).toNat (arg r 1).toNat i : Int))) :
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
    simp only [decide_eq_true_eq, agree i hi]
    simpa only [p, a, b, decide_eq_true_eq] using spec i hi)]
  have pos : 0 ≤ arg r 2 := by simp only [guard, decide_eq_true_eq] at h; exact h.2.2.1
  change (↑(((List.range stop).find? p).getD stop) : Int) =
    (((List.range stop).find? p).map Int.ofNat).getD (arg r 2)
  cases (List.range stop).find? p <;> simp [stop, Int.toNat_of_nonneg pos]

theorem lookup_ok (r : Request) (h : guard r = true) (value : Nat → Nat)
    (agree : ∀ i < (arg r 2).toNat, value i = raw (arg r 0).toNat (arg r 1).toNat i) :
    lookup r value = reference r :=
  lookup_hit_ok r h value fun i hi => by rw [agree i hi]

def full (r : Request) : Int :=
  let len := (arg r 2).toNat
  let data := RankSDK.prepare (shape r len).1 len
  lookup r fun i => data[i]?.getD 0

theorem full_ok (r : Request) (h : guard r = true) : full r = reference r :=
  lookup_ok r h _ fun i hi => read_ok r _ _ i (Nat.le_refl _) hi

-- Any proposed upper endpoint is safe. On an overshoot we can bisect the
-- exact prefix itself. Only an undershoot requires a second table.
def guided (r : Request) (k : Nat) : Int :=
  if 2*(k+1) ≤ (arg r 2).toNat then
    let data := RankSDK.prepare (shape r (k+1)).1 (k+1)
    if arg r 3 < ((data[k]?.getD 0 : Nat) : Int) then
      lookup r fun i => data[min i k]?.getD 0
    else full r
  else full r

theorem guided_ok (r : Request) (h : guard r = true) (k : Nat) :
    guided r k = reference r := by
  unfold guided
  split
  · dsimp only
    split
    · rename_i hit
      have eq (j : Nat) (hj : j ≤ k) := read_ok r (k+1) (k+1) j (Nat.le_refl _) (by omega)
      rw [eq k (Nat.le_refl _)] at hit
      apply lookup_hit_ok r h
      intro i _
      rw [eq (min i k) (Nat.min_le_right _ _)]
      by_cases le : i ≤ k
      · rw [Nat.min_eq_left le]
      · have ge : k ≤ i := by omega
        rw [Nat.min_eq_right ge]
        have mono := monotoneRaw (arg r 0).toNat (arg r 1).toNat k i ge
        omega
    · exact full_ok r h
  · exact full_ok r h

-- Prefix lengths, counting both builds in the worst case.
theorem guided_width (stop k : Nat) :
    2*(if 2*(k+1) ≤ stop then k+1+stop else stop) ≤ 3*stop := by
  split <;> omega

-- Integer evaluation of an Irwin-Hall approximation with a continuity
-- correction. D/2 = n + (m+1)/2 approximates sqrt(n*(n+m+1)).
-- No approximation, monotonicity or accuracy assumption enters guided_ok.
private def binom (n : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => binom n j * (n-j) / (j+1)

def forecast (r : Request) : Nat :=
  let m := min (arg r 0).toNat (arg r 1).toNat
  let n := max (arg r 0).toNat (arg r 1).toNat
  let stop := (arg r 2).toNat
  let budget := arg r 3
  if budget ≤ 0 then 0
  else if stop < 512 || m < 2 || m > 8 || n > 1000000000 then stop
  else
    let d := 2*n+m+1
    let total := binom (m+n) m
    let cap := min (stop/2) (m*n/2+1)
    let target := budget.toNat * ((List.range m).foldl (fun v j => v*(j+1)) 1) * d^m
    let terms := (List.range (m+1)).map fun j =>
      (d*j, if j%2 == 0 then (binom m j : Int) else -(binom m j : Int))
    let over := fun k : Nat =>
      let x := 2*k+1+m*(m+1)/2
      let v := terms.foldl (fun s (shift, c) => s + c * ((x-shift : Nat) : Int)^m) 0
      decide (target < v.toNat * total)
    -- Pad by two ranks. Near the half-width limit just build the full table.
    if over cap then bisect over 0 cap + 2 else stop

def fast (r : Request) : Int := guided r (forecast r)

theorem correct (r : Request) (h : guard r = true) : fast r = reference r :=
  guided_ok r h _
