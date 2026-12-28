import Std

/- Scores are order ranks of finite values, including indistinguishable ties.
   All labels are binary. The consumer can use any deterministic arithmetic.
   The model does not formalize Python, NumPy, or IEEE arithmetic. -/
namespace ISC.Sweep

structure Sample where
  rank : Nat
  pos : Bool

structure Row where
  rank : Nat
  tn : Nat
  fp : Nat
  fn : Nat
  tp : Nat

abbrev Sorted (xs : List Sample) := xs.Pairwise (fun a b => a.rank ≤ b.rank)

def positives (xs : List Sample) := xs.countP Sample.pos
def negatives (xs : List Sample) := xs.countP (!·.pos)

theorem partition (xs : List Sample) : negatives xs + positives xs = xs.length := by
  unfold negatives positives
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : x.pos <;> simp [h] <;> omega

-- Four direct counts on the original, potentially unordered, observations.
def reference (xs : List Sample) (t : Nat) : Row :=
  ⟨t, xs.countP (fun x => !x.pos && decide (x.rank < t)),
      xs.countP (fun x => !x.pos && decide (t ≤ x.rank)),
      xs.countP (fun x => x.pos && decide (x.rank < t)),
      xs.countP (fun x => x.pos && decide (t ≤ x.rank))⟩

theorem splitCounts (xs past rest : List Sample) (t : Nat) (label : Sample → Bool)
    (perm : xs.Perm (past ++ rest))
    (lo : ∀ x ∈ past, x.rank < t) (hi : ∀ x ∈ rest, t ≤ x.rank) :
    xs.countP (fun x => label x && decide (x.rank < t)) = past.countP label ∧
    xs.countP (fun x => label x && decide (t ≤ x.rank)) = rest.countP label := by
  constructor
  · rw [perm.countP_eq, List.countP_append,
        List.countP_eq_zero.mpr (by intro x hx; simp [Nat.not_lt.mpr (hi x hx)] :
          ∀ x ∈ rest, ¬(label x && decide (x.rank < t)) = true), Nat.add_zero]
    exact List.countP_congr fun x hx => by simp [lo x hx]
  · rw [perm.countP_eq, List.countP_append,
        List.countP_eq_zero.mpr (by intro x hx; simp [Nat.not_le.mpr (lo x hx)] :
          ∀ x ∈ past, ¬(label x && decide (t ≤ x.rank)) = true), Nat.zero_add]
    exact List.countP_congr fun x hx => by simp [hi x hx]

-- i is the exclusive prefix length, p its positive count, n and P fixed totals.
def emit (t i p n P : Nat) : Row := ⟨t, i-p, n-P-(i-p), p, P-p⟩

theorem emit_correct (xs past rest : List Sample) (t : Nat)
    (perm : xs.Perm (past ++ rest))
    (lo : ∀ x ∈ past, x.rank < t) (hi : ∀ x ∈ rest, t ≤ x.rank) :
    emit t past.length (positives past) xs.length (positives xs) = reference xs t := by
  have neg := splitCounts xs past rest t (!·.pos) perm lo hi
  have pos := splitCounts xs past rest t Sample.pos perm lo hi
  have p : positives xs = positives past + positives rest := by
    unfold positives
    rw [perm.countP_eq, List.countP_append]
  have h := perm.length_eq
  rw [List.length_append] at h
  have a := partition past
  have b := partition rest
  unfold reference emit
  rw [neg.1, neg.2, pos.1, pos.2]
  unfold positives negatives at *
  congr 1 <;> omega

-- On a sorted list the next eligible rank is strictly above the previous
-- one. The first record of each tied block emits before consuming its label.
def cuts : Nat → List Sample → List Nat
  | _, [] => []
  | low, x :: xs =>
    let tail := cuts (max low (x.rank + 1)) xs
    if low ≤ x.rank then x.rank :: tail else tail

theorem mem_cuts (xs : List Sample) (h : Sorted xs) (low t : Nat) :
    t ∈ cuts low xs ↔ low ≤ t ∧ t ∈ xs.map Sample.rank := by
  induction xs generalizing low with
  | nil => simp [cuts]
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    have bound (ht : t ∈ xs.map Sample.rank) : x.rank ≤ t := by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
      exact head y hy
    rw [cuts]
    split <;> simp only [List.map_cons, List.mem_cons, ih tail] <;>
      by_cases ht : t ∈ xs.map Sample.rank <;> simp only [ht] <;> first | omega | grind

theorem strict (xs : List Sample) (h : Sorted xs) (low : Nat) :
    (cuts low xs).Pairwise (· < ·) := by
  induction xs generalizing low with
  | nil => simp [cuts]
  | cons x xs ih =>
    have tail := (List.pairwise_cons.mp h).2
    rw [cuts]
    split
    · refine List.pairwise_cons.mpr ⟨?_, ih tail _⟩
      intro t ht
      have := ((mem_cuts xs tail _ t).mp ht).1
      omega
    · exact ih tail _

def sweep (n P : Nat) : Nat → Nat → Nat → List Sample → List Row
  | _, _, _, [] => []
  | low, i, p, x :: xs =>
    let tail := sweep n P (max low (x.rank+1)) (i+1) (p + (if x.pos then 1 else 0)) xs
    if low ≤ x.rank then emit x.rank i p n P :: tail else tail

theorem invariant (xs past rest : List Sample) (low : Nat)
    (perm : xs.Perm (past ++ rest)) (sorted : Sorted rest)
    (left : ∀ x ∈ past, x.rank < low) :
    sweep xs.length (positives xs) low past.length (positives past) rest =
      (cuts low rest).map (reference xs) := by
  induction rest generalizing past low with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    have step := ih (past ++ [x]) (max low (x.rank+1)) (by simpa using perm) tail (by
      intro y hy
      rcases List.mem_append.mp hy with ha | hb
      · have := left y ha
        omega
      · simp at hb
        subst y
        omega)
    have add : positives (past ++ [x]) = positives past + (if x.pos then 1 else 0) := by
      simp [positives, List.countP_append, List.countP_cons]
    rw [add, List.length_append, List.length_singleton] at step
    rw [sweep, cuts]
    rw [step]
    split
    · next h =>
      rw [List.map_cons, emit_correct xs past (x :: rest) x.rank perm
        (fun y hy => Nat.lt_of_lt_of_le (left y hy) h) (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | h'
          · exact Nat.le_refl _
          · exact head y h')]
    · rfl

-- Any permutation sorted by score suffices. No stability assumption.
theorem equivalent {α : Type} (choose : List Row → α) (xs order : List Sample)
    (perm : order.Perm xs) (sorted : Sorted order) :
    let ts := cuts 0 order
    ts.Pairwise (· < ·) ∧ (∀ t, t ∈ ts ↔ t ∈ xs.map Sample.rank) ∧
    choose (sweep xs.length (positives xs) 0 0 0 order) =
      choose (ts.map (reference xs)) := by
  refine ⟨strict _ sorted _, ?_, ?_⟩
  · intro t
    simpa [mem_cuts order sorted] using (perm.map Sample.rank).mem_iff (a := t)
  · exact congrArg choose (invariant xs [] order 0 perm.symm sorted (by simp))

-- The two rate keys can be ranked AFTER their evaluation, including
-- rounding. Compare from the left, preferring the earlier row on equality.
def pick (a b : Row → Nat) (x : Row) : Option Row → Option Row
  | none => some x
  | some y => if a y < a x ∨ (a x = a y ∧ b y ≤ b x) then some x else some y

def winner (a b : Row → Nat) (rows : List Row) :=
  rows.foldr (pick a b) none

theorem member (a b : Row → Nat) (rows : List Row) :
    winner a b rows = none ∧ rows = [] ∨
    ∃ y ∈ rows, winner a b rows = some y := by
  induction rows with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    right
    change ∃ y ∈ x :: xs, pick a b x (winner a b xs) = some y
    rcases ih with ⟨h, _⟩ | ⟨y, hy, e⟩
    · exact ⟨x, by simp, by rw [h]; rfl⟩
    · rw [e, pick]
      split
      · exact ⟨x, by simp, rfl⟩
      · exact ⟨y, by simp [hy], rfl⟩

-- Filter at the maximum primary key, then perform a stable secondary
-- argmax. This agrees with the full lexicographic decision on every tie.
theorem two_pass (a b : Row → Nat) (rows : List Row) (top : Nat)
    (upper : ∀ x ∈ rows, a x ≤ top) (hit : ∃ x ∈ rows, a x = top) :
    winner a b rows =
    winner (fun _ => 0) b (rows.filter (fun x => decide (a x = top))) := by
  induction rows with
  | nil => simp at hit
  | cons x xs ih =>
    have ub : ∀ y ∈ xs, a y ≤ top := fun y hy => upper y (by simp [hy])
    have ux := upper x (by simp)
    change pick a b x (winner a b xs) = _
    rw [List.filter_cons]
    by_cases tail : ∃ y ∈ xs, a y = top
    · rw [ih ub tail]
      rcases member (fun _ => 0) b (xs.filter (fun z => decide (a z = top))) with
        ⟨_, empty⟩ | ⟨z, hz, e⟩
      · obtain ⟨y, hy, ey⟩ := tail
        have : y ∈ xs.filter (fun z => decide (a z = top)) := by simp [hy, ey]
        simp [empty] at this
      · have ez := of_decide_eq_true (List.mem_filter.mp hz).2
        rw [e]
        by_cases hx : a x = top
        · simp only [hx, decide_true, ite_true, winner, List.foldr_cons] at e ⊢
          rw [e]
          simp [pick, hx, ez]
        · simp only [hx, decide_false, Bool.false_eq_true, ite_false, e]
          simp [pick, hx, ez, Nat.not_lt.mpr ux]
    · have hx : a x = top := by
        obtain ⟨z, hz, e⟩ := hit
        rcases List.mem_cons.mp hz with rfl | hz
        · exact e
        · exact False.elim (tail ⟨z, hz, e⟩)
      have empty : xs.filter (fun z => decide (a z = top)) = [] := by
        exact List.filter_eq_nil_iff.mpr (fun z hz h => tail ⟨z, hz, of_decide_eq_true h⟩)
      simp only [hx, decide_true, ite_true, empty]
      rcases member a b xs with ⟨h,_⟩ | ⟨z, hz, e⟩
      · rw [h]; rfl
      · have neq : a z ≠ top := fun h => tail ⟨z, hz, h⟩
        have lt : a z < a x := by have := ub z hz; omega
        rw [e, pick, ite_eq_left (Or.inl lt)]; rfl

-- Every stored count (including the cumulative sum) fits a signed 64-bit
-- word and is small enough for exact integer-to-binary64 conversion.
theorem bounded (past rest : List Sample) (h : (past ++ rest).length ≤ 2^53) (t : Nat) :
    let xs := past ++ rest
    let r := emit t past.length (positives past) xs.length (positives xs)
    positives xs ≤ 2^53 ∧ positives past ≤ 2^53 ∧
    r.tn + r.fp ≤ 2^53 ∧ r.fn + r.tp ≤ 2^53 ∧ 2^53 < (2^63 : Nat) := by
  have a := partition past
  have b := partition rest
  simp only [List.length_append] at h
  simp only [emit, positives, List.countP_append, List.length_append]
  unfold positives at a b
  omega

-- Connect the two passes directly to a fresh four-count loop over the
-- distinct cutoffs, without any hypothesis about the original input order.
theorem maximin (xs order : List Sample) (a b : Row → Nat) (top : Nat)
    (perm : order.Perm xs) (sorted : Sorted order)
    (upper : ∀ x ∈ sweep xs.length (positives xs) 0 0 0 order, a x ≤ top)
    (hit : ∃ x ∈ sweep xs.length (positives xs) 0 0 0 order, a x = top) :
    winner (fun _ => 0) b ((sweep xs.length (positives xs) 0 0 0 order).filter
      (fun x => decide (a x = top))) =
    winner a b ((cuts 0 order).map (reference xs)) := by
  rw [← two_pass a b _ top upper hit]
  exact (equivalent (winner a b) xs order perm sorted).2.2

#print axioms equivalent
#print axioms bounded
#print axioms maximin
end ISC.Sweep
