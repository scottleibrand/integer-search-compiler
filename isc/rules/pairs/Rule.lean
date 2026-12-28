def guard (_ : Request) := true

-- Discard an entire column, or accept an entire row. Keep duplicate entries.
def sweep (k : Int) (xs ys : List Int) (left acc : Nat) : Nat :=
  match xs, ys with
  | [], _ | _, [] => acc
  | x :: xt, y :: yt =>
    if x+y ≤ k then sweep k xt (y::yt) left (acc+left)
    else sweep k (x::xt) yt (left-1) acc
termination_by xs.length + ys.length

def up (a b : Int) := decide (a ≤ b)
def down (a b : Int) := decide (b ≤ a)

def fast (r : Request) : Int :=
  let xs := vec r 0
  let ys := vec r 1
  sweep (arg r 2) (xs.mergeSort up) (ys.mergeSort down) ys.length 0

theorem sweep_ok (k : Int) (xs ys : List Int) (acc : Nat)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≥ ·)) :
    sweep k xs ys ys.length acc = acc + count k xs ys := by
  induction xs generalizing ys acc with
  | nil => simp [sweep, count]
  | cons x xt ih =>
    obtain ⟨hxt, hx'⟩ := List.pairwise_cons.mp hx
    induction ys generalizing acc with
    | nil =>
      have zero (l : List Int) : (l.map (row k [])).sum = 0 := by
        induction l with
        | nil => rfl
        | cons z zs h => simp [h, row]
      simp [sweep, count, zero, row]
    | cons y yt jh =>
      obtain ⟨hyt, hy'⟩ := List.pairwise_cons.mp hy
      rw [sweep]
      split
      · have all : row k (y::yt) x = (y::yt).length := by
          unfold row
          apply congrArg List.length
          apply List.filter_eq_self.mpr
          intro z hz
          simp only [List.mem_cons] at hz
          have : z ≤ y := hz.elim (by intro e; omega) (hyt z)
          simp only [decide_eq_true_eq]
          omega
        rw [ih _ _ hx' hy]
        simp [count, all, Nat.add_assoc]
      · have drop : count k (x::xt) (y::yt) = count k (x::xt) yt := by
          unfold count
          apply congrArg List.sum
          apply List.map_congr_left
          intro z hz
          simp only [List.mem_cons] at hz
          have : x ≤ z := hz.elim (by intro e; omega) (hxt z)
          simp [row, show ¬z+y ≤ k by omega]
        rw [drop]
        exact jh _ hy'

theorem correct (r : Request) (_ : guard r = true) : fast r = reference r := by
  let xs := vec r 0
  let ys := vec r 1
  let k := arg r 2
  have hx : (xs.mergeSort up).Pairwise (· ≤ ·) := by
    simpa [up] using List.pairwise_mergeSort (le := up)
      (by simp [up]; omega) (by simp [up]; omega) xs
  have hy : (ys.mergeSort down).Pairwise (· ≥ ·) := by
    simpa [down, ge_iff_le] using List.pairwise_mergeSort (le := down)
      (by simp [down]; omega) (by simp [down]; omega) ys
  have py := List.mergeSort_perm ys down
  have same : row k (ys.mergeSort down) = row k ys := by
    funext z
    exact (py.filter (fun y => decide (z+y ≤ k))).length_eq
  change (↑(sweep k (xs.mergeSort up) (ys.mergeSort down) ys.length 0) : Int) = ↑(count k xs ys)
  rw [← py.length_eq, sweep_ok k _ _ _ hx hy, Nat.zero_add]
  unfold count
  rw [same, ((List.mergeSort_perm xs up).map _).sum_nat]
