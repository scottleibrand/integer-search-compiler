/-
Parts adapted from the Integer Search Compiler, rank-tail and rank-limit modules.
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
-/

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

end RankTail
namespace Shift
open RankTail

theorem increment (l : List Nat) : (skipFirst l).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold skipFirst at *
    simp [ih]
    omega

theorem shiftBase (m : Nat) : base (m+1) = base m + m := by
  cases m with
  | zero => rfl
  | succ t =>
    simp only [base, Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
    omega

theorem enumerated (m n : Nat) (k : Int) : raw m n k = words m n k := by
  have sizes (i j : Nat) : ∀ l ∈ picks i j, l.length = i := by
    induction i generalizing j with
    | zero => simp [picks]
    | succ i ih =>
      induction j with
      | zero => simp [picks, includeFirst]; exact ih 0
      | succ j jh =>
        simp only [picks.eq_3, List.mem_append, List.mem_map]
        rintro l (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
        · simp [includeFirst, ih _ _ h]
        · simp [skipFirst, jh _ h]
  have take0 (i j : Nat) (c : Int) :
      (((picks i j).map includeFirst).filter fun s =>
        decide ((s.sum : Int) - ↑(base (i+1)) ≤ c)).length = raw i j c := by
    rw [List.filter_map, List.length_map]
    unfold raw
    apply congrArg List.length
    apply List.filter_congr
    intro l h
    have e : (includeFirst l).sum = l.sum+i := by
      simpa [includeFirst, skipFirst, sizes i j l h] using increment l
    simp only [Function.comp_apply, e, shiftBase]
    simp only [decide_eq_decide]
    omega
  have skip0 (i j : Nat) (c : Int) :
      (((picks i j).map skipFirst).filter fun s =>
        decide ((s.sum : Int) - ↑(base i) ≤ c)).length = raw i j (c-i) := by
    rw [List.filter_map, List.length_map]
    unfold raw
    apply congrArg List.length
    apply List.filter_congr
    intro l h
    simp only [Function.comp_apply, increment, sizes i j l h]
    simp only [decide_eq_decide]
    omega
  induction m generalizing n k with
  | zero => by_cases h : 0 ≤ k <;> simp [raw, picks, words, base, h]
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      unfold raw
      rw [picks.eq_2, take0, ih]
      cases m <;> simp [words]
    | succ n jh =>
      unfold raw
      rw [picks.eq_3, List.filter_append, List.length_append, take0, skip0,
          ih, jh, words.eq_3]

-- Compute a bounded prefix, using the current row for the positive shift.
def next (prev : Array Nat) (m n cap len : Nat) :=
  len.fold (fun j _ (a : Array Nat) =>
    a.push (prev[j]?.getD 0 + (if m+1 ≤ j then a[j-(m+1)]?.getD 0 else 0)
      - (if n+(m+1) ≤ j then prev[j-(n+(m+1))]?.getD 0 else 0))) (Array.emptyWithCapacity cap)

def table (m n len : Nat) :=
  m.fold (fun i _ a => next a i n len len) (Array.replicate len 1)

theorem prefixOK (m n len : Nat) : ∀ j < len,
    (table m n len)[j]? = some (countLE m n j) := by
  induction m with
  | zero => intro j h; simp [table, h, countLE]
  | succ m ih =>
    let prev := table m n len
    have aux (l : Nat) (hl : l ≤ len) :
        (next prev m n len l).size = l ∧
        ∀ j < l, (next prev m n len l)[j]? = some (countLE (m+1) n j) := by
      induction l with
      | zero => simp [next]
      | succ t ht =>
        obtain ⟨sz, eq⟩ := ht (by omega)
        unfold next at *
        rw [Nat.fold_succ, Array.size_push, sz]
        refine ⟨rfl, ?_⟩
        intro j hj
        rw [Array.getElem?_push, sz]
        by_cases h : j = t
        · subst j
          have low : (if m+1 ≤ t then (next prev m n len t)[t-(m+1)]?.getD 0 else 0) =
              (if m+1 ≤ t then step (countLE m n) m n (t-(m+1)) else 0) := by
            split
            · unfold next; rw [eq (t-(m+1)) (by omega), countLE.eq_2]; rfl
            · rfl
          have high : (if n+(m+1) ≤ t then prev[t-(n+(m+1))]?.getD 0 else 0) =
              (if n+(m+1) ≤ t then countLE m n (t-(n+(m+1))) else 0) := by
            split
            · rw [show prev = table m n len from rfl, ih _ (by omega)]; rfl
            · rfl
          simp only [↓reduceIte]
          rw [countLE.eq_2, step]
          unfold next at low
          rw [low, high, show prev = table m n len from rfl, ih t (by omega)]
          rfl
        · simp only [h, ↓reduceIte]
          exact eq j (by omega)
    unfold table
    rw [Nat.fold_succ]
    exact (aux len (by omega)).2
def Cuts (hit : Nat → Bool) (stop k : Nat) : Prop :=
  k ≤ stop ∧ ∀ i, i < stop → (hit i = true ↔ k ≤ i)
theorem cut (p : Nat → Bool)
    (mono : ∀ i j, i ≤ j → p i = true → p j = true) (s : Nat) :
    Cuts p s (((List.range s).find? p).getD s) := by
  induction s with
  | zero => simp [Cuts]
  | succ s ih =>
    rw [List.range_succ, List.find?_append]
    cases e : (List.range s).find? p with
    | none =>
      have miss := List.find?_eq_none.mp e
      simp only [List.mem_range] at miss
      cases h : p s <;> simp [Cuts, h] <;>
        intro j hj <;> by_cases lt : j < s
      all_goals first | simp [miss j lt]; omega | subst_vars; have : j = s := by omega
      all_goals subst j; simp [h]
    | some t =>
      rw [e] at ih
      change Cuts p s t at ih
      change Cuts p (s+1) t
      have hit := List.find?_some e
      obtain ⟨ht, hp⟩ := ih
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases lt : i < s
      · exact hp i lt
      · have : t ≤ i := by omega
        simp [this, mono _ _ this hit]

theorem monotoneRaw (m n i j : Nat) (h : i ≤ j) :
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

-- The product of the first d numerator factors of a Gaussian binomial.
-- Stop expanding as soon as even the smallest shift is out of range.
def product (f : Int → Int) (n : Nat) : Nat → Int → Int
  | 0, k => f k
  | d+1, k =>
    if k ≤ n then f k
    else product f n d k - product f n d (k - ↑(n+(d+1)))

theorem prod_small (f : Int → Int) (n d : Nat) (k : Int) (h : k ≤ n) :
    product f n d k = f k := by cases d <;> simp [product, h]

theorem prod_step (f : Int → Int) (n d : Nat) (k : Int)
    (hf : ∀ i, i < 0 → f i = 0) :
    product f n (d+1) k = product f n d k - product f n d (k - ↑(n+(d+1))) := by
  rw [product]
  split
  · rw [prod_small _ _ _ _ (by omega), prod_small _ _ _ _ (by omega), hf (k - ↑(n+(d+1))) (by omega)]
    omega
  · rfl

-- After applying any number of numerator factors, the next denominator
-- cancels by differencing at the corresponding step.
def unrestricted (m w : Nat) (k : Int) : Int := words m w k

theorem cancel (m w n d : Nat) (k : Int) (hk : k ≤ w) :
    product (unrestricted (m+1) w) n d k -
    product (unrestricted (m+1) w) n d (k - ↑(m+1)) =
    product (unrestricted m w) n d k := by
  induction d generalizing k with
  | zero =>
    have e := balance m w k
    rw [neg m w _ (by omega)] at e
    simp only [product, unrestricted]
    omega
  | succ d ih =>
    have hz (a : Nat) (i : Int) (h : i < 0) : unrestricted a w i = 0 := by
      simp [unrestricted, neg _ _ _ h]
    rw [prod_step _ _ _ _ (hz _), prod_step _ _ d _ (hz _), prod_step _ _ d _ (hz _),
      show k - ↑(m+1) - ↑(n+(d+1)) = k - ↑(n+(d+1)) - ↑(m+1) by omega]
    have := ih k hk
    have := ih (k - ↑(n+(d+1))) (by omega)
    omega

theorem prod_negative (m w n d : Nat) (k : Int) (h : k < 0) :
    product (unrestricted m w) n d k = 0 := by
  rw [prod_small _ _ _ _ (by omega)]
  simp [unrestricted, neg _ _ _ h]

theorem exact_prod (m w n : Nat) (k : Int) (hk : k ≤ w) :
    product (unrestricted m w) n m k = words m n k := by
  induction m generalizing k with
  | zero => simp [product, unrestricted, words]
  | succ m ih =>
    by_cases h : k < 0
    · rw [prod_negative _ _ _ _ _ h, neg _ _ _ h]; rfl
    have aux (t : Nat) (ht : t ≤ w) :
        product (unrestricted (m+1) w) n (m+1) t = words (m+1) n t := by
      induction t using Nat.strongRecOn with
      | ind t jh =>
        have lower (i : Int) (hi : i < t) :
            product (unrestricted (m+1) w) n (m+1) i = words (m+1) n i := by
          by_cases hn : i < 0
          · rw [prod_negative _ _ _ _ _ hn, neg _ _ _ hn]; rfl
          · simpa [Int.toNat_of_nonneg (by omega : 0 ≤ i)] using jh i.toNat (by omega) (by omega)
        have e := cancel m w n (m+1) t (by omega)
        rw [lower (↑t - ↑(m+1)) (by omega), prod_step (unrestricted m w) n m _ (by
          intro i hn; simp [unrestricted, neg _ _ _ hn]),
          ih _ (by omega), ih _ (by omega)] at e
        have := balance m n t
        omega
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ k)] using aux k.toNat (by omega)

/-!
For fixed m, the unlimited cumulative counts are a quasipolynomial of
degree at most m and period dividing p = lcm(1,...,m). The following
proof uses differences only. For each residue r we evaluate at r+p*q
by summing binomial(q,i) times the ith forward difference at r. The
identity bin_mul justifies the exact divisions inside the evaluator.
-/
def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | q+1, i+1 => bin q (i+1) + bin q i

theorem bin_mul (q i : Nat) :
    bin q (i+1) * (i+1) + bin q i * i = bin q i * q := by
  induction q generalizing i with
  | zero => cases i <;> simp [bin]
  | succ q ih =>
    cases i with
    | zero =>
      have := ih 0
      simp only [bin, Nat.mul_zero, Nat.one_mul] at *
      omega
    | succ i =>
      have u := ih i
      have v := ih (i+1)
      rw [bin.eq_3 q (i+1), bin.eq_3 q i]
      simp only [Nat.add_mul, Nat.mul_succ] at *
      omega

theorem bin_next (q i : Nat) :
    bin q i * (q-i) / (i+1) = bin q (i+1) := by
  rw [Nat.mul_sub, ← bin_mul, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

def series (z : Nat → Int) (q : Nat) : Nat → Int
  | 0 => 0
  | d+1 => series z q d + z d * ↑(bin q d)

theorem series_step (z : Nat → Int) (q d : Nat) :
    series z (q+1) (d+1) = series z q (d+1) + series (fun i => z (i+1)) q d := by
  induction d with
  | zero => simp [series, bin]
  | succ d ih =>
    rw [series, ih, series.eq_2 z q (d+1), series.eq_2 (fun i => z (i+1)) q d,
      bin, Int.natCast_add, Int.mul_add]
    omega

theorem series_zero (z : Nat → Int) (d : Nat) : series z 0 (d+1) = z 0 := by
  induction d with
  | zero => simp [series, bin]
  | succ d ih => rw [series, ih, bin]; simp

def delta (f : Nat → Int) (p : Nat) : Nat → Nat → Int
  | 0, k => f k
  | s+1, k => delta f p s (k+p) - delta f p s k

theorem newton (f : Nat → Int) (p q i d k : Nat)
    (hz : ∀ j, delta f p (i+d+1) j = 0) :
    series (fun a => delta f p (i+a) k) q (d+1) = delta f p i (p*q+k) := by
  induction q generalizing i d with
  | zero => simp [series_zero]
  | succ q ih =>
    rw [series_step, ih i d hz, Nat.mul_succ,
      show p*q+p+k = p*q+k+p by omega]
    cases d with
    | zero =>
      have h := hz (p*q+k)
      rw [Nat.add_zero, delta] at h
      rw [series]
      omega
    | succ d =>
      have h := ih (i+1) d (by rw [show i+1+d = i+(d+1) by omega]; exact hz)
      simp only [show ∀ a, i+1+a = i+(a+1) from fun a => by omega] at h
      rw [h, delta]
      omega

def free (m k : Nat) : Int := ↑(words m k k)

theorem free_eq (m k w : Nat) (h : k ≤ w) : free m k = ↑(words m w k) := by
  unfold free
  rw [← clipBoth m k k, ← clipBoth m w k, Nat.min_eq_right h, Nat.min_self]

theorem free_diff (m k : Nat) :
    free (m+1) (k+(m+1)) - free (m+1) k = free m (k+(m+1)) := by
  let t := k+(m+1)
  have e := balance m t t
  rw [neg m t _ (by omega), show (↑t : Int) - ↑(m+1) = ↑k by omega] at e
  rw [free_eq (m+1) k t (by omega)]
  unfold free
  change (↑(words (m+1) t t) : Int) - ↑(words (m+1) t k) = ↑(words m t t)
  omega

theorem delta_diff (m k p i : Nat) :
    delta (free (m+1)) p i (k+(m+1)) - delta (free (m+1)) p i k =
    delta (free m) p i (k+(m+1)) := by
  induction i generalizing k with
  | zero => exact free_diff m k
  | succ i ih =>
    simp only [delta, show k+(m+1)+p = k+p+(m+1) by omega]
    have := ih k
    have := ih (k+p)
    omega

def period : Nat → Nat
  | 0 => 1
  | m+1 => Nat.lcm (period m) (m+1)

theorem period_pos (m : Nat) : 0 < period m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.lcm_pos ih (Nat.succ_pos _)

-- Differencing with stride m+1 lowers the dimension. By induction,
-- the m+1 differences at stride p therefore give an (m+1)-periodic
-- sequence, killed by one more stride p since m+1 divides p.
theorem annihilate (m p : Nat) (hp : period m ∣ p) (k : Nat) :
    delta (free m) p (m+1) k = 0 := by
  induction m generalizing k with
  | zero => simp [delta, free, words]; split <;> omega
  | succ m ih =>
    have h := ih (Nat.dvd_trans (Nat.dvd_lcm_left _ _) hp)
    have rep (t : Nat) :
        delta (free (m+1)) p (m+1) (k+(m+1)*t) = delta (free (m+1)) p (m+1) k := by
      induction t with
      | zero => simp
      | succ t ht =>
        rw [Nat.mul_succ, ← Nat.add_assoc]
        have e := delta_diff m (k+(m+1)*t) p (m+1)
        rw [h] at e
        omega
    obtain ⟨t, ht⟩ := Nat.dvd_trans (Nat.dvd_lcm_right (period m) (m+1)) hp
    have e := rep t
    rw [← ht] at e
    rw [delta, e]; omega

-- Store forward differences by degree. At each step the last period
-- disappears, and the first period is retained for interpolation.
def differences (p : Nat) : Nat → Array Int → List (Array Int)
  | 0, _ => []
  | d+1, a =>
    a :: differences p d (Array.ofFn fun k : Fin (p*d) =>
      (a[k.val+p]?.getD 0) - (a[k.val]?.getD 0))

def poly (q r : Nat) : List (Array Int) → Nat → Nat → Int
  | [], _, _ => 0
  | a::as, i, c =>
    a[r]?.getD 0 * ↑c + poly q r as (i+1) (c*(q-i)/(i+1))

def tailSum (z : Nat → Int) (q : Nat) : Nat → Nat → Int
  | 0, _ => 0
  | d+1, i => z i * ↑(bin q i) + tailSum z q d (i+1)

theorem tail_eq (z : Nat → Int) (q d i : Nat) :
    tailSum z q d i + series z q i = series z q (i+d) := by
  induction d generalizing i with
  | zero => simp [tailSum]
  | succ d ih =>
    have := ih (i+1)
    rw [series, show i+1+d = i+(d+1) by omega] at this
    rw [tailSum]; omega

theorem poly_ok (f : Nat → Int) (q p r : Nat) (hr : r < p)
    (d i : Nat) (a : Array Int)
    (ha : ∀ k < p*d, a[k]?.getD 0 = delta f p i k) :
    poly q r (differences p d a) i (bin q i) =
      tailSum (fun s => delta f p s r) q d i := by
  induction d generalizing i a with
  | zero => rfl
  | succ d ih =>
    rw [differences, poly, tailSum, bin_next, ha _ (by rw [Nat.mul_succ]; omega)]
    congr 1
    apply ih
    intro k hk
    rw [Array.getElem?_ofFn, dite_eq_left hk, Option.getD_some]
    dsimp only
    rw [ha _ (by rw [Nat.mul_succ]; omega), ha _ (by rw [Nat.mul_succ]; omega)]
    rfl

-- The initial table needs exactly m+1 complete periods, independent of
-- the largest job. At m=8 this is 7560 entries before differencing.
def initial (m p : Nat) : Array Int :=
  (table m (p*(m+1)) (p*(m+1))).map Int.ofNat

def pre (m p : Nat) := differences p (m+1) (initial m p)

theorem pre_ok (m p k : Nat) (hp : p = period m) :
    poly (k/p) (k%p) (pre m p) 0 1 = free m k := by
  have hr := Nat.mod_lt k (hp.symm ▸ period_pos m : 0 < p)
  have init (j : Nat) (hj : j < p*(m+1)) :
      (initial m p)[j]?.getD 0 = delta (free m) p 0 j := by
    rw [initial, Array.getElem?_map, prefixOK _ _ _ _ hj, count_correct, delta, free_eq _ _ _ (Nat.le_of_lt hj)]
    rfl
  let z := fun i => delta (free m) p i (k%p)
  have h := newton (free m) p (k/p) 0 m (k%p) (by
    rw [Nat.zero_add]; exact annihilate m p (hp ▸ Nat.dvd_refl _))
  simp only [Nat.zero_add, Nat.div_add_mod, delta] at h
  have t := tail_eq z (k/p) (m+1) 0
  rw [series, Int.add_zero, Nat.zero_add] at t
  simpa only [bin.eq_1, pre] using (poly_ok (free m) (k/p) p (k%p) hr (m+1) 0 _ init).trans (t.trans h)

-- Shifted probes often land in the first table. Use those entries
-- directly and reserve Newton interpolation for larger indices.
def readFree (rows : List (Array Int)) (m p : Nat) (i : Int) : Int :=
  if i < 0 then 0 else
  let k := i.toNat
  if k < p*(m+1) then (rows.headD #[])[k]?.getD 0
  else poly (k/p) (k%p) rows 0 1

theorem readFree_ok (m : Nat) (j : Int) (w : Nat) (hj : j ≤ w) :
    readFree (pre m (period m)) m (period m) j = unrestricted m w j := by
  unfold readFree unrestricted
  split
  · rw [neg _ _ _ (by omega)]; rfl
  · dsimp only
    split
    · rename_i h
      rw [pre, differences]
      change (initial m (period m))[j.toNat]?.getD 0 = _
      rw [initial, Array.getElem?_map, prefixOK _ _ _ _ h, count_correct, Option.map_some, Option.getD_some]
      change (↑(words m (period m * (m + 1)) j.toNat) : Int) = _
      rw [
        ← free_eq _ _ _ (Nat.le_of_lt h), free_eq _ _ w (by omega),
        Int.toNat_of_nonneg (by omega)]

    · rw [pre_ok _ _ _ rfl, free_eq _ _ w (by omega), Int.toNat_of_nonneg (by omega)]

def speedy (rows : List (Array Int)) (m p n k : Nat) : Nat :=
  (product (readFree rows m p) n m k).toNat

theorem speedy_ok (m n k : Nat) :
    speedy (pre m (period m)) m (period m) n k = raw m n k := by
  let p := period m
  let f := readFree (pre m p) m p
  have eq (d : Nat) (i : Int) (hi : i ≤ k) :
      product f n d i = product (unrestricted m k) n d i := by
    have base' (j : Int) (hj : j ≤ k) : f j = unrestricted m k j := by
      exact readFree_ok m j k hj
    induction d generalizing i with
    | zero => exact base' _ hi
    | succ d ih =>
      rw [product, product, base' _ hi, ih i hi, ih _ (by omega)]
  change (product f n m k).toNat = _
  rw [eq _ _ (by omega), exact_prod _ _ _ _ (by omega), Int.toNat_natCast, enumerated]

-- For an initial guess only, approximate the centered rank sum by a
-- rescaled sum of independent continuous uniforms with matched variance
-- to first order in 1/n. The search always certifies both boundaries.
def scale : Nat := 100000000
def size (m n : Nat) := m.fold (fun i _ a => a*(n+i+1)/(i+1)) 1
def guide (m d : Nat) : Nat :=
  let denom := scale^m * m.fold (fun i _ a => a*(i+1)) 1
  bisect (fun k =>
    let y := product (fun j => ↑(j.toNat^m)) scale m k
    decide (y.toNat * d > denom)) 0 (m*scale)

-- The two common confidence levels share their guides across the batch.
-- Other budgets use the same computation with a rounded-down divisor.
-- Even a zero budget is valid because Nat division by zero is total.
def guess (m a c n b : Nat) : Nat :=
  let d := size m n / b
  let u := if d = 40 then a else if d = 200 then c else guide m d
  (u*(4*n+2*(m+1)) + 2*scale - (m*(m+1))*scale)/(4*scale)

def near (hit : Nat → Bool) (stop g : Nat) : Nat :=
  let i := min g (stop-1)
  if hit i then
    if i = 0 || !hit (i-1) then i else bisect hit 0 (i-1)
  else
    if i+1 = stop || hit (i+1) then i+1 else bisect hit (i+2) stop

theorem near_ok (hit : Nat → Bool) (stop g k : Nat) (hs : 0 < stop)
    (bound : k ≤ stop) (spec : ∀ i, i < stop → (hit i = true ↔ k ≤ i)) :
    near hit stop g = k := by
  unfold near
  let i := min g (stop-1)
  have hi : i < stop := by unfold i; omega
  have e := spec i hi
  change (if hit i then (if i = 0 || !hit (i-1) then i else bisect hit 0 (i-1))
    else (if i+1 = stop || hit (i+1) then i+1 else bisect hit (i+2) stop)) = _
  split
  · rename_i yes
    have := e.mp yes
    have before := spec (i-1) (by omega)
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, before] at h
      omega
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, before] at h
      exact bisect_cut _ _ _ _ (by omega) (by omega) (fun j _ _ => spec j (by omega))
  · rename_i no
    have : i < k := Nat.lt_of_not_ge (fun h => no (e.mpr h))
    by_cases endp : i+1 = stop
    · simp [endp]; omega
    have after := spec (i+1) (by omega)
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, after] at h
      omega
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, after] at h
      exact bisect_cut _ _ _ _ (by omega) bound (fun j _ hj => spec j hj)

def one (m g : Nat) (value : Nat → Nat → Nat) (n b : Nat) : Nat :=
  near (fun i => decide (b < value n i)) (m*n+1) g

theorem one_ok (m g : Nat) (value : Nat → Nat → Nat) (n b : Nat)
    (agree : ∀ i < m*n+1, value n i = raw m n i) :
    one m g value n b = trimRank m n b := by
  let p := fun i : Nat => decide (b < raw m n i)
  have mono (i j : Nat) (le : i ≤ j) : p i = true → p j = true := by
    have := monotoneRaw m n i j le
    simp only [p, decide_eq_true_eq]
    omega
  obtain ⟨bound, spec⟩ := cut p mono (m*n+1)
  apply near_ok _ _ _ _ (Nat.succ_pos _) bound
  intro i hi
  rw [agree i hi]
  exact spec i hi

def fallback (m n b : Nat) :=
  let data := table m n (m*n+1)
  one m 0 (fun _ i => data[i]?.getD 0) n b

end Shift

-- Limit numerator expansion and period growth to small m. Larger m
-- uses the direct row recurrence with no subset expansion.
open Shift in
def solve (m : Nat) (jobs : List (Nat × Nat)) : List Nat :=
  if m ≤ 9 then
    let p := period m
    let rows := pre m p
    let a := guide m 40
    let c := guide m 200
    jobs.map fun (n,b) => one m (guess m a c n b) (speedy rows m p) n b
  else jobs.map fun (n,b) => fallback m n b

open Shift RankTail in
theorem correct (m : Nat) (jobs : List (Nat × Nat)) : solve m jobs = target m jobs := by
  unfold solve target
  split
  · apply List.map_congr_left
    intro ⟨n,b⟩ _
    exact one_ok _ _ _ _ _ (fun i _ => speedy_ok _ _ _)
  · apply List.map_congr_left
    intro ⟨n,b⟩ _
    refine one_ok m 0 (fun _ i => (table m n (m*n+1))[i]?.getD 0) n b ?_
    intro i hi
    rw [prefixOK _ _ _ _ hi, Option.getD_some, count_correct, ← enumerated]
