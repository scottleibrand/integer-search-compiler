import Std

/-!
Rank words have m letters X and n letters Y. Count pairs Y before X.
Splitting on the first letter either removes an X at no cost or removes
a Y at cost m. A one-letter alphabet admits just the constant word.
Use integer cutoffs to extend the cumulative counts by zero on the left.
-/
namespace RankTail

def words : Nat → Nat → Int → Nat
  | 0, _, k => if 0 ≤ k then 1 else 0
  | _ + 1, 0, k => if 0 ≤ k then 1 else 0
  | m + 1, n + 1, k => words m (n+1) k + words (m+1) n (k - (m+1 : Nat))
termination_by m n _ => m + n

theorem neg (m n : Nat) (k : Int) (hk : k < 0) : words m n k = 0 := by
  induction m generalizing n k with
  | zero => simp [words, hk]
  | succ m ih =>
    induction n generalizing k with
    | zero => simp [words, hk]
    | succ n jh => rw [words.eq_3, ih _ _ hk, jh _ (by omega)]

-- Same words split by their last letter.
theorem last (m n : Nat) (k : Int) :
    words (m+1) (n+1) k = words (m+1) n k + words m (n+1) (k - (n+1 : Nat)) := by
  induction m generalizing n k with
  | zero =>
    induction n generalizing k with
    | zero => simp [words]
    | succ n ih =>
      rw [words.eq_3, ih (k - (1 : Nat)), words.eq_3 k 0 n]
      simp only [words.eq_1, Int.natCast_add, Int.natCast_one, Nat.zero_add]
      rw [show k - 1 - (↑n + 1) = k - (↑n + 1 + 1) by omega]
      omega
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      rw [words.eq_3, ih 0 k, words.eq_3 (k - (1 : Nat)) m 0]
      simp only [words.eq_2, Int.natCast_add, Int.natCast_one, Nat.zero_add]
      rw [show k - 1 - (↑m + 1) = k - (↑m + 1 + 1) by omega]
      omega
    | succ n jh =>
      rw [words.eq_3, ih (n+1) k, jh (k - (m+1+1 : Nat)),
          words.eq_3 k (m+1) n, words.eq_3 (k - (n+1+1 : Nat)) m (n+1)]
      rw [show k - (↑(m+1+1 : Nat)) - (↑(n+1 : Nat)) =
          k - (↑(n+1+1 : Nat)) - (↑(m+1 : Nat)) by omega]
      omega

-- Eliminate the dependency on the column n-1. This is the linear
-- recurrence underlying multiplication by (1-z^(n+i))/(1-z^i).
theorem balance (m n : Nat) (k : Int) :
    words (m+1) n k + words m n (k - ↑(n+(m+1))) =
    words m n k + words (m+1) n (k - ↑(m+1)) := by
  cases n with
  | zero =>
    cases m <;> simp [words]
  | succ n =>
    rw [words.eq_3 k m n, last m n (k - ↑(m+1))]
    rw [show k - ↑(n+1+(m+1)) = k - ↑(m+1) - ↑(n+1) by omega]
    omega

-- One row, with natural subtraction after adding the earlier entry.
def step (prev : Nat → Nat) (m n k : Nat) : Nat :=
  prev k + (if m+1 ≤ k then step prev m n (k-(m+1)) else 0)
    - (if n+(m+1) ≤ k then prev (k-(n+(m+1))) else 0)
termination_by k

def countLE : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | m + 1, n, k => step (countLE m n) m n k

theorem count_correct (m n k : Nat) : countLE m n k = words m n k := by
  induction m generalizing k with
  | zero => simp [countLE, words]
  | succ m ih =>
    induction k using Nat.strongRecOn with
    | ind k jh =>
      rw [countLE, step, ih]
      have low : (if m+1 ≤ k then step (countLE m n) m n (k-(m+1)) else 0) =
          words (m+1) n (↑k - ↑(m+1)) := by
        split
        · rw [← countLE.eq_2, jh _ (by omega), Int.natCast_sub (by omega)]
        · rw [neg _ _ _ (by omega)]
      have high : (if n+(m+1) ≤ k then countLE m n (k-(n+(m+1))) else 0) =
          words m n (↑k - ↑(n+(m+1))) := by
        split
        · rw [ih, Int.natCast_sub (by omega)]
        · rw [neg _ _ _ (by omega)]
      rw [low, high, ← balance, Nat.add_sub_cancel]

-- All rows beyond k are identical at entry k.
theorem truncated (m n k : Nat) : countLE (min m k) n k = words m n k := by
  rw [count_correct]
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : m+1 ≤ k
    · rw [Nat.min_eq_left h]
    rw [Nat.min_eq_right (by omega : k ≤ m+1)]
    rw [Nat.min_eq_right (by omega : k ≤ m)] at ih
    have hb := balance m n k
    rw [neg m n _ (by omega), neg (m+1) n (↑k - ↑(m+1)) (by omega)] at hb
    omega

-- The planner may transpose the rectangle before choosing how many
-- prefix rows it needs.
theorem swap (m n : Nat) (k : Int) : words m n k = words n m k := by
  induction m generalizing n k with
  | zero => cases n <;> simp [words]
  | succ m ih =>
    induction n generalizing k with
    | zero => simp [words]
    | succ n jh =>
      rw [words.eq_3 k m n, last n m k, ih, jh]

-- The complete sample space can exceed the word budget even when the
-- queried prefix agrees with that of a much smaller rectangle.
theorem clipBoth (m n k : Nat) :
    words (min m k) (min n k) k = words m n k := by
  rw [← count_correct, truncated, swap, ← count_correct, truncated, swap]

-- Independent specification: enumerate the scores of all label words,
-- keeping one entry per word including duplicate scores.
def scores : Nat → Nat → List Nat
  | 0, _ => [0]
  | _ + 1, 0 => [0]
  | m + 1, n + 1 => scores m (n+1) ++ (scores (m+1) n).map (· + (m+1))
termination_by m n => m + n

def tally (k : Int) (xs : List Nat) := (xs.filter fun (x : Nat) => decide (↑x ≤ k)).length

theorem shift (k : Int) (i : Nat) (xs : List Nat) :
    tally k (xs.map (· + i)) = tally (k - ↑i) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (↑(x+i) : Int) ≤ k ↔ ↑x ≤ k - ↑i := by omega
    simp only [tally, List.map_cons, List.filter_cons, h] at *
    split <;> simp_all

theorem enumerate (m n : Nat) (k : Int) : words m n k = tally k (scores m n) := by
  induction m generalizing n k with
  | zero => by_cases h : 0 ≤ k <;> simp [words, scores, tally, h]
  | succ m ih =>
    induction n generalizing k with
    | zero => by_cases h : 0 ≤ k <;> simp [words, scores, tally, h]
    | succ n jh =>
      rw [words.eq_3, ih, jh, scores.eq_3, ← shift]
      simp [tally]

theorem certified (m n k : Nat) :
    countLE (min (min m n) k) (max m n) k = tally k (scores m n) := by
  rw [truncated, ← enumerate]
  by_cases h : m ≤ n
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right (by omega : n ≤ m), Nat.max_eq_left (by omega : n ≤ m), swap]

-- Complement for an inclusive CDF. The reflected threshold is mn-k-1,
-- not mn-k. Use integers so the formula includes the ends of support.
theorem reflection (m n : Nat) (k : Int) :
    words m n k + words n m (↑m * ↑n - k - 1) = (scores m n).length := by
  induction m generalizing n k with
  | zero =>
    cases n <;> simp [scores, words] <;> split <;> split <;> omega
  | succ m ih =>
    induction n generalizing k with
    | zero => simp [scores, words] <;> split <;> split <;> omega
    | succ n jh =>
      rw [words.eq_3 k m n, words.eq_3 _ n m, scores.eq_3, List.length_append,
          List.length_map, ← ih (n+1) k, ← jh (k - ↑(m+1))]
      simp only [Int.natCast_succ, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      rw [show ↑m * ↑n + ↑n + (↑m + 1) - k - 1 - (↑n + 1) =
          ↑m * ↑n + ↑m - k - 1 by omega]
      rw [show ↑m * ↑n + ↑n + (↑m + 1) - k - 1 =
          ↑m * ↑n + ↑n - (k - (↑m + 1)) - 1 by omega]
      omega

theorem upper (m n k r : Nat) (hr : (r : Int) = ↑m * ↑n - ↑k - 1) :
    (scores m n).length - countLE (min (min m n) r) (max m n) r =
      tally k (scores m n) := by
  rw [certified, ← enumerate, ← enumerate, ← reflection m n k, ← hr, swap n m, Nat.add_sub_cancel]

#print axioms certified
#print axioms upper
end RankTail
