/-
MIT License

Copyright (c) 2026 Scott Leibrand

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
Adapted from isc/rules/pairs in integer-search-compiler (8b8b06b).
-/
abbrev Request := Array (List Int)
def vec (r : Request) (i : Nat) := r[i]?.getD []
def arg (r : Request) (i : Nat) := (vec r i).headD 0
def row (k : Int) (ys : List Int) (x : Int) :=
  (ys.filter fun y => decide (x+y ≤ k)).length

def count (k : Int) (xs ys : List Int) := (xs.map (row k ys)).sum

def reference (r : Request) : Int := count (arg r 2) (vec r 0) (vec r 1)
def pairGuard (_ : Request) := true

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

theorem correct (r : Request) (_ : pairGuard r = true) : fast r = reference r := by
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
abbrev State := Int × Int
abbrev M := Except VeriPy.Error

def step (k x y : Int) (s : State) : M (ForInStep State) :=
  if k ≥ y+x then pure (.yield (s.1+1, s.2+1))
  else pure (.yield (s.1, s.2+1))

theorem inner (k x : Int) (ys : List Int) (a b : Int) :
    forIn ys (a,b) (step k x) =
      Except.ok (a + (row k ys x : Int), b + (ys.length : Int)) := by
  induction ys generalizing a b with
  | nil => simp [row]; rfl
  | cons y ys ih =>
    rw [List.forIn_cons]
    by_cases h : x+y ≤ k
    · simp [step, Int.add_comm y x, h, row] at ih ⊢
      rw [ih]; simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]
    · simp [step, Int.add_comm y x, h, row] at ih ⊢
      rw [ih]; simp [Int.add_comm, Int.add_left_comm]

def visit (k : Int) (ys : List Int) (x : Int) (s : State) : M (ForInStep State) := do
  let z ← forIn ys (s.1, (0 : Int)) (step k x)
  pure (.yield (z.1, s.2+1))

theorem outer (k : Int) (xs ys : List Int) (a b : Int) :
    forIn xs (a,b) (visit k ys) =
      Except.ok (a + (count k xs ys : Int), b + (xs.length : Int)) := by
  induction xs generalizing a b with
  | nil => simp [count]; rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    simp [visit, inner, count] at ih ⊢
    change forIn xs (a + ↑(row k ys x), b+1) (visit k ys) = _
    rw [ih]; simp [Int.add_assoc, Int.add_comm, Int.add_left_comm]

theorem source (xs ys : List Int) (limit : Int) :
    delayed xs ys limit = Except.ok (count (limit-7) xs ys : Int) := by
  change (do let z ← forIn xs ((0 : Int), (0 : Int)) (visit (limit-7) ys)
             pure z.1 : M Int) = _
  rw [outer]
  simp
  rfl

theorem sameRow (xs ys : List Int) (k v : Int) (h : ∀ x ∈ xs, x = v) :
    count k xs ys = xs.length * row k ys v := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have e := ih (fun z hz => h z (by simp [hz]))
    simp only [count] at *
    simp [e, h x (by simp), Nat.succ_mul, Nat.add_comm]

def constantAttempt (xs ys : List Int) (limit : Int) : Option Int :=
  let v := xs.headD 0
  if xs.all (· == v) then some ↑(xs.length * row (limit-7) ys v)
  else none

theorem accepted (xs ys : List Int) (limit value : Int)
    (ok : constantAttempt xs ys limit = some value) :
    Except.ok value = delayed xs ys limit := by
  rw [source]
  unfold constantAttempt at ok
  dsimp only at ok
  split at ok
  · rename_i h
    simp only [List.all_eq_true, beq_iff_eq] at h
    rw [sameRow xs ys _ _ h, Option.some.inj ok]
  · contradiction

def guarded (xs ys : List Int) (limit : Int) : M Int :=
  match constantAttempt xs ys limit with
  | some z => .ok z
  | none => delayed xs ys limit

theorem guarded_ok (xs ys : List Int) (limit : Int) :
    guarded xs ys limit = delayed xs ys limit := by
  unfold guarded
  cases h : constantAttempt xs ys limit with
  | none => rfl
  | some z => exact accepted xs ys limit z h

def sortedCount (xs ys : List Int) (limit : Int) : M Int :=
  .ok (fast #[xs, ys, [limit-7]])

theorem sorted_ok (xs ys : List Int) (limit : Int) :
    sortedCount xs ys limit = delayed xs ys limit := by
  rw [source, sortedCount, correct _ rfl]
  rfl

#print axioms source
#print axioms guarded_ok
#print axioms sorted_ok
