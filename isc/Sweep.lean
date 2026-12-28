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

/- Arbitrary requested cutoffs. A score and a threshold inhabit the SAME
   finite ordered alphabet. Equal values at a cutoff predict positive. -/
namespace ISC.Sweep.Grid

def Cut (g : List Nat) (s b : Nat) :=
  ∀ i (hi : i < g.length), b ≤ i ↔ s < g[i]

-- Only the two adjacent thresholds are needed to validate a proposal.
def Neighbors (g : List Nat) (s b : Nat) :=
  b ≤ g.length ∧
  (∀ j (hj : j < g.length), j+1 = b → g[j] ≤ s) ∧
  (∀ hb : b < g.length, s < g[b])

theorem checked (g : List Nat) (s b : Nat) (sorted : g.Pairwise (· ≤ ·))
    (ok : Neighbors g s b) : Cut g s b := by
  obtain ⟨bound, prev, next⟩ := ok
  have mono := List.pairwise_iff_getElem.mp sorted
  intro i hi
  constructor
  · intro h
    have bn := next (by omega)
    rcases Nat.eq_or_lt_of_le h with e | e
    · subst b; exact bn
    exact Nat.lt_of_lt_of_le bn (mono b i (by omega) hi e)
  · intro h
    by_cases bad : b ≤ i
    · exact bad
    have p := prev (b-1) (by omega) (by omega)
    have less : i ≤ b-1 := by omega
    rcases Nat.eq_or_lt_of_le less with e | e
    · subst i; omega
    have := mono i (b-1) hi (by omega) e
    omega

def exactSlot (g : List Nat) (s : Nat) := g.countP (fun t => decide (t ≤ s))

theorem search (g : List Nat) (s : Nat) (sorted : g.Pairwise (· ≤ ·)) :
    Cut g s (exactSlot g s) := by
  induction g with
  | nil => simp [Cut]
  | cons t ts ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    intro i hi
    by_cases before : t ≤ s
    · cases i with
      | zero => simp [exactSlot, before, Nat.not_lt.mpr before]
      | succ i =>
        have h := ih tail i (by simpa using hi)
        simpa [exactSlot, before] using h
    · have gt : ∀ z ∈ t::ts, s < z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | h
        · omega
        exact Nat.lt_of_lt_of_le (by omega) (head z h)
      have empty : exactSlot (t::ts) s = 0 := List.countP_eq_zero.mpr
        fun z hz => by simp [Nat.not_le.mpr (gt z hz)]
      simp [empty, gt _ (List.getElem_mem hi)]

-- No numerical premise on the predictor. It can even be adversarial.
noncomputable def repair (g : List Nat) (s b : Nat) : Nat := by
  classical
  exact if Neighbors g s b then b else exactSlot g s

theorem repaired (g : List Nat) (s b : Nat) (sorted : g.Pairwise (· ≤ ·)) :
    Cut g s (repair g s b) := by
  unfold repair
  split
  · exact checked _ _ _ sorted ‹_›
  · exact search _ _ sorted

def bin (label : Bool) (b : Nat) := 2*b + label.toNat

theorem injective (a b : Nat) (y z : Bool) :
    bin y a = bin z b ↔ a = b ∧ y = z := by
  cases y <;> cases z <;> simp [bin] <;> omega

def hist (xs : List Sample) (slot : Nat → Nat) (label : Bool) (i : Nat) :=
  xs.countP (fun x => decide (bin x.pos (slot x.rank) = bin label i))

def cumulative (h : Nat → Nat) : Nat → Nat
  | 0 => h 0
  | i+1 => cumulative h i + h (i+1)

theorem prefixCounts (xs : List Sample) (slot : Nat → Nat) (label : Bool) (i : Nat) :
    cumulative (hist xs slot label) i =
    xs.countP (fun x => decide (x.pos = label ∧ slot x.rank ≤ i)) := by
  induction i with
  | zero =>
    simp only [cumulative, hist]
    apply List.countP_congr
    intro x _
    simp [injective, and_comm]
  | succ i ih =>
    rw [cumulative, ih]
    clear ih
    induction xs with
    | nil => simp [hist]
    | cons x xs hx =>
      simp only [hist, List.countP_cons, decide_eq_true_eq, injective] at hx ⊢
      split <;> split <;> split <;> grind

def hits (xs : List Sample) (label : Bool) :=
  xs.countP (fun x => decide (x.pos = label))

def gridRow (xs : List Sample) (slot : Nat → Nat) (g : List Nat) (i : Fin g.length) : Row :=
  let tn := cumulative (hist xs slot false) i
  let fn := cumulative (hist xs slot true) i
  ⟨g[i], tn, hits xs false - tn, fn, hits xs true - fn⟩

theorem align (xs : List Sample) (g : List Nat) (slot : Nat → Nat)
    (cut : ∀ s, Cut g s (slot s)) (i : Fin g.length) (label : Bool) :
    cumulative (hist xs slot label) i =
    xs.countP (fun x => decide (x.pos = label ∧ x.rank < g[i])) := by
  rw [prefixCounts]
  apply List.countP_congr
  intro x _
  simp [cut _ i i.isLt]

theorem totals (xs : List Sample) (t : Nat) (label : Bool) :
    hits xs label = xs.countP (fun x => decide (x.pos = label ∧ x.rank < t)) +
                    xs.countP (fun x => decide (x.pos = label ∧ t ≤ x.rank)) := by
  unfold hits
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    split <;> split <;> split <;> grind

theorem row_eq (xs : List Sample) (g : List Nat) (slot : Nat → Nat)
    (cut : ∀ s, Cut g s (slot s)) (i : Fin g.length) :
    gridRow xs slot g i = reference xs g[i] := by
  simp only [gridRow, align xs g slot cut i, totals xs g[i], Nat.add_sub_cancel_left]
  simp [reference]

-- The restoration map can request any order, with arbitrary repetitions.
-- An arbitrary downstream deterministic function sees exactly the original rows.
theorem restored {α : Type} (use : List Row → α) (xs : List Sample) (g : List Nat)
    (sorted : g.Pairwise (· ≤ ·)) (guess : Nat → Nat) (order : List (Fin g.length)) :
    use (order.map (gridRow xs (fun s => repair g s (guess s)) g)) =
    use (order.map (fun i => reference xs g[i])) := by
  apply congrArg use
  exact List.map_congr_left fun i _ => row_eq xs g _ (fun s => repaired g s (guess s) sorted) i

-- The lower bound supplied by sorting one class and searching on the left.
-- The two pieces may be in any order within their respective partitions.
def Split (xs : List Sample) (label : Bool) (t k : Nat) :=
  ∃ before after : List Nat,
    ((xs.filter (fun x => decide (x.pos = label))).map Sample.rank).Perm (before ++ after) ∧
    (∀ r ∈ before, r < t) ∧ (∀ r ∈ after, t ≤ r) ∧ before.length = k

theorem lowerBound (xs : List Sample) (label : Bool) (t k : Nat)
    (split : Split xs label t k) :
    k = xs.countP (fun x => decide (x.pos = label ∧ x.rank < t)) := by
  obtain ⟨before, after, perm, lo, hi, rfl⟩ := split
  let p := fun r => decide (r < t)
  have a : before.countP p = before.length :=
    List.countP_eq_length.mpr fun r hr => by simp [p, lo r hr]
  have b : after.countP p = 0 :=
    List.countP_eq_zero.mpr fun r hr => by simp [p, Nat.not_lt.mpr (hi r hr)]
  have h := perm.countP_eq (p := p)
  rw [List.countP_append, a, b, Nat.add_zero, List.countP_map, List.countP_filter] at h
  rw [← h]
  apply List.countP_congr
  intro x _
  simp [p, and_comm]

def fromBelow (xs : List Sample) (t tn fn : Nat) : Row :=
  ⟨t, tn, hits xs false - tn, fn, hits xs true - fn⟩

theorem sortedRow (xs : List Sample) (t tn fn : Nat)
    (neg : Split xs false t tn) (pos : Split xs true t fn) :
    fromBelow xs t tn fn = reference xs t := by
  rw [lowerBound _ _ _ _ neg, lowerBound _ _ _ _ pos]
  simp only [fromBelow, totals xs t, Nat.add_sub_cancel_left]
  simp [reference]

-- The last cumulative slot includes every sample, even at the last tie.
theorem lastPrefix (xs : List Sample) (g : List Nat) (guess : Nat → Nat) (label : Bool) :
    cumulative (hist xs (fun s => repair g s (guess s)) label) g.length = hits xs label := by
  rw [prefixCounts]
  apply List.countP_congr
  intro x _
  have h : repair g x.rank (guess x.rank) ≤ g.length := by
    unfold repair
    split
    · exact (‹Neighbors _ _ _›).1
    · exact List.countP_le_length
  simp [h]

-- The matrix counts all negative predictions, then subtracts false negatives.
def below (xs : List Sample) (t : Nat) :=
  xs.countP (fun x => decide (x.rank < t))

def matrixRow (xs : List Sample) (t : Nat) : Row :=
  let fn := xs.countP (fun x => decide (x.pos = true ∧ x.rank < t))
  fromBelow xs t (below xs t - fn) fn

theorem matrix_eq (xs : List Sample) (t : Nat) : matrixRow xs t = reference xs t := by
  have h : below xs t =
      xs.countP (fun x => decide (x.pos = false ∧ x.rank < t)) +
      xs.countP (fun x => decide (x.pos = true ∧ x.rank < t)) := by
    unfold below
    induction xs with
    | nil => simp
    | cons x xs ih =>
      cases e : x.pos <;> by_cases c : x.rank < t <;>
        simp [e, c, ih] <;> omega
  simp only [matrixRow, h, Nat.add_sub_cancel, fromBelow, totals xs t, Nat.add_sub_cancel_left]
  simp [reference]

#print axioms lastPrefix
#print axioms matrix_eq
#print axioms sortedRow
#print axioms repaired
#print axioms prefixCounts
#print axioms restored
end ISC.Sweep.Grid
