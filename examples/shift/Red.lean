namespace Rank

theorem sumSucc (l : List Nat) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

theorem lens (m n : Nat) : ∀ l ∈ picks m n, l.length = m := by
  induction m generalizing n with
  | zero => simp [picks]
  | succ m ih =>
    induction n with
    | zero =>
      rw [picks]
      intro l hl
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
      simp [includeFirst, ih 0 x hx]
    | succ n jh =>
      rw [picks]
      intro l hl
      rcases List.mem_append.mp hl with h|h
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        simp [includeFirst, ih _ x hx]
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
        simp [skipFirst, jh x hx]

theorem baseS (m : Nat) : base (m+1) = base m + m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [base, Nat.add_sub_cancel]
    rw [Nat.add_mul, Nat.mul_add (m+1) m]
    simp
    omega

theorem inc (m n : Nat) (k : Int) :
    (((picks m n).map includeFirst).filter fun s => decide ((s.sum : Int) - ↑(base (m+1)) ≤ k)).length =
    raw m n k := by
  rw [List.filter_map, List.length_map, raw]
  congr 1
  apply List.filter_congr
  intro x hx
  simp [includeFirst, sumSucc, lens m n x hx, baseS]
  omega

theorem raw0 (m : Nat) (k : Int) : raw (m+1) 0 k = raw m 0 k := by
  unfold raw
  rw [picks]
  exact inc m 0 k

theorem rawS (m n : Nat) (k : Int) :
    raw (m+1) (n+1) k = raw m (n+1) k + raw (m+1) n (k - (m+1 : Nat)) := by
  unfold raw
  rw [picks, List.filter_append, List.length_append, inc]
  unfold raw
  rw [List.filter_map, List.length_map]
  congr 2
  apply List.filter_congr
  intro x hx
  simp [skipFirst, sumSucc, lens (m+1) n x hx]
  omega

theorem mono (m n : Nat) (i j : Nat) (h : i ≤ j) : raw m n i ≤ raw m n j := by
  unfold raw
  let p (k : Nat) := fun s : List Nat => decide ((s.sum : Int) - ↑(base m) ≤ k)
  have h' := List.length_filter_le (p i) ((picks m n).filter (p j))
  rw [List.filter_filter] at h'
  have e : (fun s => p i s && p j s) = p i := by
    funext s
    apply Bool.eq_iff_iff.mpr
    simp [p]
    omega
  rw [e] at h'
  exact h'

-- Apply m finite differences at strides n+1 through n+m.
def prod (n : Nat) (f : Int → Int) : Nat → Int → Int
  | 0, k => f k
  | m+1, k => prod n f m k - prod n f m (k - ((n + m + 1 : Nat) : Int))

theorem first (n m : Nat) (f : Int → Int) (k : Int) :
    prod n f (m+1) k = prod (n+1) f m k - prod (n+1) f m (k - (n+1 : Nat)) := by
  induction m generalizing k with
  | zero => simp [prod]
  | succ m ih =>
    rw [prod, ih, ih, prod, prod]
    rw [show n + (m+1) + 1 = n+1+m+1 by omega]
    rw [show k - (↑(n+1+m+1) : Int) - ↑(n+1) = k - ↑(n+1) - ↑(n+1+m+1) by omega]
    omega

theorem transfer (n m d : Nat) (f g : Int → Int) (k : Int)
    (h : ∀ j ≤ k, f j - f (j - d) = g j) :
    prod n f m k - prod n f m (k-d) = prod n g m k := by
  induction m generalizing k with
  | zero => exact h k (by omega)
  | succ m ih =>
    rw [prod, prod, prod]
    have a := ih k h
    have b := ih (k - (n+m+1 : Nat)) (fun j hj => h j (by omega))
    rw [show k - ↑d - ↑(n+m+1) = k - ↑(n+m+1) - ↑d by omega]
    omega

theorem step (m n : Nat) (f g : Int → Int) (k : Int)
    (h : ∀ j ≤ k, f j - f (j - (m+1 : Nat)) = g j) :
    prod (n+1) f (m+1) k = prod (n+1) g m k + prod n f (m+1) (k - (m+1 : Nat)) := by
  rw [prod, first]
  rw [show k - ↑(m+1) - ↑(n+1) = k - ↑(n+1+m+1) by omega]
  have := transfer (n+1) m (m+1) f g k h
  omega

@[inline] def readT (a : Array Int) (j : Int) : Int :=
  if j < 0 then 0 else a[j.toNat]?.getD 0

def fill (a : Array Int) (d : Nat) (acc : Array Int) : Nat → Array Int
  | 0 => acc
  | r+1 =>
    let v := a[acc.size]?.getD 0 +
      (if acc.size < d then 0 else acc[acc.size - d]?.getD 0)
    fill a d (acc.push v) r

def Valid (a : Array Int) (d : Nat) (acc : Array Int) : Prop :=
  ∀ j : Int, j < acc.size → readT acc j - readT acc (j - d) = readT a j

theorem readOld (a : Array Int) (v j : Int) (h : j < a.size) :
    readT (a.push v) j = readT a j := by
  by_cases hj : j < 0
  · simp [readT, hj]
  have h1 : j.toNat < a.size := by omega
  have h2 : j.toNat < (a.push v).size := by simp; omega
  simp [readT, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2, Array.getElem_push_lt h1]

theorem fillOk (a : Array Int) (d : Nat) (hd : 0 < d) (acc : Array Int)
    (r : Nat) (ok : Valid a d acc) :
    (fill a d acc r).size = acc.size+r ∧ Valid a d (fill a d acc r) := by
  induction r generalizing acc with
  | zero => exact ⟨rfl, ok⟩
  | succ r ih =>
    rw [fill]
    let v := a[acc.size]?.getD 0 +
      (if acc.size < d then 0 else acc[acc.size - d]?.getD 0)
    have h : Valid a d (acc.push v) := by
      intro j hj
      simp only [Array.size_push] at hj
      rw [readOld _ _ (j - d) (by omega)]
      by_cases lt : j < acc.size
      · rw [readOld _ _ j lt]
        exact ok j lt
      have eq : j = acc.size := by omega
      subst j
      have g : readT (acc.push v) acc.size = v := by simp [readT]; omega
      rw [g]
      have sub : (↑acc.size - ↑d : Int).toNat = acc.size - d := by omega
      simp [v, readT, sub, show (↑acc.size - ↑d : Int) < 0 ↔ acc.size < d by omega]
      omega
    obtain ⟨s, p⟩ := ih (acc.push v) h
    exact ⟨s.trans (by simp; omega), p⟩

def table (size : Nat) : Nat → Array Int
  | 0 => Array.replicate size 1
  | m+1 => fill (table size m) (m+1) (Array.mkEmpty size) size

theorem diff (size m : Nat) (k : Int) (hk : k < size) :
    readT (table size (m+1)) k - readT (table size (m+1)) (k - (m+1 : Nat)) =
    readT (table size m) k := by
  rw [table]
  obtain ⟨s, p⟩ := fillOk (table size m) (m+1) (by omega) (Array.mkEmpty size) size (by
    intro j hj
    simp at hj
    simp [readT, hj])
  apply p k
  rw [s]; simpa using hk

theorem prodOk (size m n : Nat) (k : Int) (hk : k < size) :
    prod n (readT (table size m)) m k = raw m n k := by
  induction m generalizing n k with
  | zero =>
    rw [prod, table, readT, raw, picks]
    split
    · simp [base, show ¬ 0 ≤ k by omega]
    · have h : k.toNat < size := by omega
      simp [base, h, show 0 ≤ k by omega]
  | succ m ih =>
    induction n generalizing k with
    | zero =>
      rw [prod, raw0, ← ih 0 k hk]
      simp only [Nat.zero_add]
      apply transfer
      exact fun j hj => diff size m j (by omega)
    | succ n jh =>
      rw [step _ _ _ (readT (table size m)) _ (fun j hj => diff size m j (by omega)),
          ih _ _ hk, jh _ (by omega), rawS]
      omega

-- Prune terms past the beginning of the row.
def evalP (a : Array Int) (n : Nat) : Nat → Nat → Int
  | 0, k => a[k]?.getD 0
  | m+1, k =>
    let d := n + m + 1
    if k < d then evalP a n m k
    else evalP a n m k - evalP a n m (k-d)

theorem prodNeg (a : Array Int) (n m : Nat) (k : Int) (hk : k < 0) :
    prod n (readT a) m k = 0 := by
  induction m generalizing k with
  | zero => simp [prod, readT, hk]
  | succ m ih =>
    rw [prod, ih k hk, ih _ (by omega)]
    rfl

theorem evalEq (a : Array Int) (n m k : Nat) :
    evalP a n m k = prod n (readT a) m k := by
  induction m generalizing k with
  | zero => simp [evalP, prod, readT, show ¬ (↑k : Int) < 0 by omega]
  | succ m ih =>
    rw [evalP, prod]
    split
    · rw [prodNeg _ _ _ (↑k - ↑(n+m+1)) (by omega), ih, Int.sub_zero]
    · rw [ih, ih, Int.natCast_sub (by omega)]

theorem cutoff (m n b i : Nat) (hi : i ≤ m*n) :
    trimRank m n b ≤ i ↔ b < raw m n i := by
  unfold trimRank
  cases he : (List.range (m*n+1)).find? (fun i : Nat => decide (b < raw m n i)) with
  | none =>
    have h := List.find?_eq_none.mp he i (List.mem_range.mpr (by omega))
    simp at h
    simp
    omega
  | some j =>
    obtain ⟨p,_,q⟩ := List.find?_range_eq_some.mp he
    simp only [decide_eq_true_eq] at p
    change j ≤ i ↔ _
    constructor
    · exact fun h => Nat.lt_of_lt_of_le p (mono m n j i h)
    · intro h
      apply Nat.le_of_not_lt
      intro hh
      have := q i hh
      simp [h] at this

theorem cutoffBound (m n b : Nat) : trimRank m n b ≤ m*n+1 := by
  unfold trimRank
  cases he : (List.range (m*n+1)).find? (fun i : Nat => decide (b < raw m n i)) with
  | none => exact Nat.le_refl _
  | some j => exact Nat.le_of_lt (List.mem_range.mp (List.find?_range_eq_some.mp he).2.1)

-- The unrestricted table does not depend on the row length past the requested index.
theorem stable (s t m : Nat) (k : Int) (hs : k < s) (ht : k < t) :
    readT (table s m) k = readT (table t m) k := by
  induction m generalizing k with
  | zero =>
    by_cases neg : k < 0
    · simp [readT, neg]
    simp [readT, table, show k.toNat < s by omega, show k.toNat < t by omega]
  | succ m ih =>
    have fold (w : Nat) (hw : k.toNat ≤ w) :
        readT (table s (m+1)) k = readT (table t (m+1)) k := by
      induction w generalizing k with
      | zero =>
        by_cases h : k < 0
        · simp [readT, h]
        have p := diff s m k hs
        have q := diff t m k ht
        rw [ih k hs ht] at p
        have zero (a : Array Int) : readT a (k - ↑(m+1)) = 0 :=
          by rw [readT, ite_eq_left (by omega)]
        rw [zero] at p q
        omega
      | succ w jh =>
        have p := diff s m k hs
        have q := diff t m k ht
        rw [ih k hs ht, jh (k - ↑(m+1)) (by omega) (by omega) (by omega)] at p
        omega
    exact fold k.toNat (Nat.le_refl _)

def unlim (m k : Nat) := readT (table (k+1) m) k

theorem delta (m k : Nat) :
    unlim (m+1) (k+(m+1)) - unlim (m+1) k = unlim m (k+(m+1)) := by
  unfold unlim
  have e := diff (k+(m+1)+1) m (↑(k+(m+1))) (by omega)
  rw [show (↑(k+(m+1)) : Int) - ↑(m+1) = ↑k by omega,
    stable _ (k+1) (m+1) (↑k) (by omega) (by omega)] at e
  exact e

-- Differences on a residue class modulo t = lcm(1,...,m). After m+1
-- differences the partition sequence vanishes, as shown in vanish.
def fd (t : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, k => f k
  | i+1, k => fd t f i (k+t) - fd t f i k

theorem deltaFD (t i m k : Nat) : fd t (unlim (m+1)) i (k+(m+1)) -
    fd t (unlim (m+1)) i k = fd t (unlim m) i (k+(m+1)) := by
  induction i generalizing k with
  | zero => exact delta m k
  | succ i ih =>
    rw [fd, fd, fd, show k+(m+1)+t = k+t+(m+1) by omega]
    have := ih (k+t)
    have := ih k
    omega

theorem vanish (t m : Nat) (h : ∀ d : Nat, 0 < d → d ≤ m → d ∣ t) (k : Nat) :
    fd t (unlim m) (m+1) k = 0 := by
  induction m generalizing k with
  | zero =>
    have h0 (j : Nat) : unlim 0 j = 1 := by
      simp [unlim, readT, table, show ¬ (j : Int) < 0 by omega]
    simp [fd, h0]
  | succ m ih =>
    have e (j : Nat) : fd t (unlim (m+1)) (m+1) (j+(m+1)) =
        fd t (unlim (m+1)) (m+1) j := by
      have p := deltaFD t (m+1) m j
      rw [ih (fun d hd hdm => h d hd (by omega))] at p
      omega
    have ee (i : Nat) : fd t (unlim (m+1)) (m+1) (k+(m+1)*i) =
        fd t (unlim (m+1)) (m+1) k := by
      induction i with
      | zero => simp
      | succ i ih' => rw [Nat.mul_succ, ← Nat.add_assoc, e, ih']
    obtain ⟨i, hi⟩ := h (m+1) (by omega) (by omega)
    have := ee i
    rw [← hi] at this
    rw [fd, this, Int.sub_self]

def C : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | q+1, i+1 => C q i + C q (i+1)

def dot (w v : Nat → Int) : Nat → Int
  | 0 => w 0 * v 0
  | i+1 => dot w v i + w (i+1) * v (i+1)

theorem dotSucc (q m : Nat) (v : Nat → Int) :
    dot (C (q+1)) v m + C q m * v (m+1) = dot (C q) (fun i => v i + v (i+1)) m := by
  induction m with
  | zero => simp [dot,C]
  | succ m ih =>
    rw [dot, dot, C, Int.add_mul, Int.mul_add]
    omega

theorem newton (t m q k : Nat) (h : ∀ d : Nat, 0 < d → d ≤ m → d ∣ t) :
    dot (C q) (fun i => fd t (unlim m) i k) m = unlim m (k+t*q) := by
  induction q generalizing k with
  | zero =>
    have e (i : Nat) : dot (C 0) (fun j => fd t (unlim m) j k) i = unlim m k := by
      induction i with
      | zero => simp [dot,C,fd]
      | succ i ih => rw [dot, ih]; simp [C]
    simpa using e m
  | succ q ih =>
    have e := dotSucc q m (fun i => fd t (unlim m) i k)
    have d (i : Nat) : fd t (unlim m) i k + fd t (unlim m) (i+1) k =
        fd t (unlim m) i (k+t) := by rw [fd]; omega
    simp only [d, vanish t m h, Int.mul_zero, Int.add_zero] at e
    rw [e, ih, Nat.mul_succ, show k+t+t*q = k+(t*q+t) by omega]

abbrev Row := Array Int
abbrev Mat := Array Row
@[inline] def atI (a : Row) (i : Nat) : Int := a[i]?.getD 0
@[inline] def row (a : Mat) (i : Nat) : Row := a[i]?.getD #[]

def series (step : Row → Row) (a : Row) (xs : Mat) : Nat → Mat
  | 0 => xs.push a
  | i+1 => series step (step a) (xs.push a) i

theorem seriesOk (step : Row → Row) (P : Nat → Row → Prop)
    (hs : ∀ i a, P i a → P (i+1) (step a))
    (a : Row) (xs : Mat) (n : Nat)
    (ha : P xs.size a) (hx : ∀ i < xs.size, P i (row xs i)) :
    ∀ i ≤ xs.size+n, P i (row (series step a xs n) i) := by
  induction n generalizing a xs with
  | zero =>
    intro i hi
    rw [series]
    by_cases h : i < xs.size
    · have e : row (xs.push a) i = row xs i := by simp [row, h, Array.getElem?_eq_getElem (show _ < (xs.push a).size from Nat.lt_trans h (by simp)), Array.getElem_push_lt h]
      rw [e]
      exact hx i h
    · have : i = xs.size := by omega
      subst i
      simpa [row] using ha
  | succ n ih =>
    rw [series]
    intro i hi
    apply ih _ _ (by simpa using hs _ _ ha) _ _ (by simp; omega)
    intro j hj
    by_cases h : j < xs.size
    · have e : row (xs.push a) j = row xs j := by simp [row, h, Array.getElem?_eq_getElem (show _ < (xs.push a).size from Nat.lt_trans h (by simp)), Array.getElem_push_lt h]
      rw [e]
      exact hx j h
    · simp at hj
      have : j = xs.size := by omega
      subst j
      simpa [row] using ha

def pascal (m n : Nat) :=
  series (fun a => Array.ofFn fun i : Fin (m+1) =>
    if i.val = 0 then 1 else atI a (i.val-1) + atI a i.val)
    #[1] (Array.mkEmpty (n+1)) n

theorem pascalOk (m n q : Nat) (hq : q ≤ n) :
    ∀ i ≤ m, atI (row (pascal m n) q) i = C q i := by
  unfold pascal
  apply seriesOk _ (fun j a => ∀ i ≤ m, atI a i = C j i) _ _ _ _ _ _ _ (by simpa using hq)
  · intro j a h i hi
    have il : i < m+1 := by omega
    cases i with
    | zero => simp [atI, C]
    | succ i =>
      rw [C, ← h _ hi, ← h _ (by omega)]
      simp [atI, il]
  · intro i hi
    cases i <;> simp [atI,C]
  · simp

-- Each row stores a finite-difference order. Starting with (m+1)*t
-- entries leaves t distinct starting residues even after m differences.
def cols (t m : Nat) :=
  let len := t*(m+1)
  series (fun a => Array.ofFn fun i : Fin (a.size-t) => atI a (i.val+t) - atI a i.val)
    (table len m) (Array.mkEmpty (m+1)) m

theorem tableSize (n m : Nat) : (table n m).size = n := by
  cases m with
  | zero => simp [table]
  | succ m =>
    rw [table]
    have s := (fillOk (table n m) (m+1) (by omega) (Array.mkEmpty n) n (by
      intro j hj
      simp at hj
      simp [readT,hj])).1
    simpa using s

theorem colsOk (t m i k : Nat) (hi : i ≤ m) (hk : k < t) :
    atI (row (cols t m) i) k = fd t (unlim m) i k := by
  let P (j : Nat) (a : Row) := a.size = t*(m+1)-t*j ∧
    ∀ l < a.size, atI a l = fd t (unlim m) j l
  have h : P i (row (cols t m) i) := by
    unfold cols
    apply seriesOk _ P _ _ _ _ _ _ _ (by simpa using hi)
    · intro j a ha
      constructor
      · simp [ha.1, Nat.mul_succ, Nat.sub_sub]
      · intro l hl
        simp at hl
        rw [fd, ← ha.2 _ (by omega), ← ha.2 _ (by omega)]
        simp [atI, hl]
    · constructor
      · simp [tableSize]
      · intro l hl
        rw [tableSize] at hl
        change _ = fd t (unlim m) 0 l
        rw [fd, unlim]
        rw [stable _ (t*(m+1)) m (↑l) (by omega) (by omega)]
        simp [atI,readT,show ¬ (l : Int) < 0 by omega]
    · simp
  apply h.2
  rw [h.1,Nat.mul_succ]
  have := Nat.mul_le_mul_left t hi
  omega

def weighted (w : Row) (cs : Mat) (r : Nat) : Nat → Int
  | 0 => atI w 0 * atI (row cs 0) r
  | i+1 => weighted w cs r i + atI w (i+1) * atI (row cs (i+1)) r

theorem weightedEq (w : Row) (cs : Mat) (r m : Nat) :
    weighted w cs r m = dot (atI w) (fun i => atI (row cs i) r) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [weighted, ih, dot]

def extrap (t m : Nat) (cs ws : Mat) (k : Nat) : Int :=
  let r := k%t
  let w := row ws (k/t)
  weighted w cs r m

theorem extrapOk (t m N k : Nat) (ht : 0 < t)
    (h : ∀ d : Nat, 0 < d → d ≤ m → d ∣ t) (hk : k ≤ N) :
    extrap t m (cols t m) (pascal m (N/t)) k = unlim m k := by
  have he (i : Nat) (hi : i ≤ m) :
      dot (atI (row (pascal m (N/t)) (k/t))) (fun j => atI (row (cols t m) j) (k%t)) i =
      dot (C (k/t)) (fun j => fd t (unlim m) j (k%t)) i := by
    have pw := pascalOk m (N/t) (k/t) (Nat.div_le_div_right hk)
    induction i with
    | zero => simp [dot, pw _ hi, colsOk t m _ _ hi (Nat.mod_lt k ht)]
    | succ i ih =>
      rw [dot, dot, ih (by omega), pw _ hi, colsOk t m _ _ hi (Nat.mod_lt k ht)]
  unfold extrap
  dsimp only
  rw [weightedEq]
  exact (he m (Nat.le_refl _)).trans ((newton t m _ _ h).trans (congrArg (unlim m) (Nat.mod_add_div k t)))

def query (f : Nat → Int) (n : Nat) : Nat → Nat → Int
  | 0, k => f k
  | m+1, k =>
    let d := n+m+1
    if k < d then query f n m k
    else query f n m k - query f n m (k-d)

theorem queryOk (f : Nat → Int) (M N n : Nat) (hf : ∀ k ≤ N, f k = unlim M k)
    (k : Nat) (hk : k ≤ N) : query f n M k = raw M n k := by
  have e (m j : Nat) (hj : j ≤ N) : query f n m j = evalP (table (N+1) M) n m j := by
    induction m generalizing j with
    | zero =>
      rw [query, evalP, hf j hj, unlim, stable _ (N+1) M (↑j) (by omega) (by omega)]
      simp [readT, show ¬ (j : Int) < 0 by omega]
    | succ m ih =>
      rw [query,evalP]
      split
      · exact ih _ hj
      · rw [ih _ hj, ih _ (by omega)]
  rw [e M k hk, evalEq, prodOk _ _ _ _ (by omega)]

def bisect (f : Nat → Int) (m n b lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi)/2
    if (b : Int) < query f n m mid then bisect f m n b lo mid
    else bisect f m n b (mid+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem bisectOk (f : Nat → Int) (N m n b lo hi : Nat) (hf : ∀ k ≤ N, f k = unlim m k)
    (hl : lo ≤ trimRank m n b) (hu : trimRank m n b ≤ hi) (h1 : hi ≤ m*n+1)
    (h2 : hi ≤ N+1) : bisect f m n b lo hi = trimRank m n b := by
  rw [bisect]
  split
  · have e := cutoff m n b ((lo+hi)/2) (by omega)
    dsimp only
    rw [queryOk _ _ _ _ hf _ (by omega)]
    split
    · exact bisectOk _ _ _ _ _ _ _ hf hl (e.mpr (by omega)) (by omega) (by omega)
    · exact bisectOk _ _ _ _ _ _ _ hf (by omega) hu h1 h2
  · omega
termination_by hi-lo
decreasing_by all_goals omega

def period : Nat → Nat
  | 0 => 1
  | m+1 => Nat.lcm (period m) (m+1)

theorem periodOk (m : Nat) :
    0 < period m ∧ ∀ d : Nat, 0 < d → d ≤ m → d ∣ period m := by
  induction m with
  | zero => simp [period]; omega
  | succ m ih =>
    rw [period]
    refine ⟨Nat.lcm_pos ih.1 (by omega), ?_⟩
    intro d hd hm
    by_cases e : d = m+1
    · subst d
      exact Nat.dvd_lcm_right _ _
    exact Nat.dvd_trans (ih.2 d hd (by omega)) (Nat.dvd_lcm_left _ _)

def calculate (f : Nat → Int) (m n b g : Nat) :=
  let hi := m*n+1
  if g+2 < hi then
    if (b : Int) < query f n m (g+2) then
      let lo := g-2
      if (b : Int) < query f n m lo then bisect f m n b 0 lo
      else bisect f m n b (lo+1) (g+2)
    else bisect f m n b (g+3) hi
  else bisect f m n b 0 hi

theorem calcOk (f : Nat → Int) (m n b g N : Nat) (hn : m*n ≤ N)
    (hf : ∀ k ≤ N, f k = unlim m k) :
    calculate f m n b g = trimRank m n b := by
  have hb := cutoffBound m n b
  have e (j : Nat) (hj : j ≤ m*n) : (b : Int) < query f n m j ↔ trimRank m n b ≤ j := by
    rw [queryOk _ _ _ _ hf _ (by omega), cutoff _ _ _ _ hj]
    omega
  unfold calculate
  dsimp only
  split
  · simp only [show ((b : Int) < query f n m (g+2)) = _ from propext (e (g+2) (by omega))]
    split
    · simp only [show ((b : Int) < query f n m (g-2)) = _ from propext (e (g-2) (by omega))]
      split <;> apply bisectOk _ _ _ _ _ _ _ hf <;> omega
    · apply bisectOk _ _ _ _ _ _ _ hf <;> omega
  · apply bisectOk _ _ _ _ _ _ _ hf <;> omega

def bound (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p::ps => max (m*p.1) (bound m ps)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => choose n m * (n+m+1) / (m+1)

abbrev Hint := Nat × Nat × Nat

-- Keep up to two estimates keyed by the approximate reciprocal tail
-- probability. Rescale an old cutoff around its continuity-corrected
-- origin. The guess only selects probes, each checked exactly.
def go (f : Nat → Int) (m : Nat) (a c : Hint) : List (Nat × Nat) → List Nat
  | [] => []
  | (n,b)::ps =>
    let d := choose n m / (b+1)
    let x := if a.1 = d then a else c
    let off := m*(m+1)/4
    let g := ((x.2.2+off)*(2*n+m+1)+(2*x.2.1+m+1)/2)/(2*x.2.1+m+1)-off
    let v := calculate f m n b g
    let y := if x.1 = d && x.2.1 > n then x else (d,n,v)
    v :: go f m y (if a.1 = d then c else a) ps

theorem goOk (f : Nat → Int) (m N : Nat) (a c : Hint) (jobs : List (Nat × Nat))
    (hn : bound m jobs ≤ N) (hf : ∀ k ≤ N, f k = unlim m k) :
    go f m a c jobs = target m jobs := by
  induction jobs generalizing a c with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk n b =>
      simp only [bound, Nat.max_le] at hn
      rw [go, target,List.map_cons]
      simp only [calcOk f m n b _ N hn.1 hf, ih _ _ hn.2, target]
      <;> rfl

-- Use a record to ensure the compiler shares preprocessing across all
-- queries instead of eta-expanding prepare into a per-index function.
structure Oracle where
  evaluate : Nat → Int
  pad : Nat

def prepare (m N : Nat) : Oracle :=
  let t := period m
  if t*(m+1) < N && N/t ≤ 4000 then
    ⟨extrap t m (cols t m) (pascal m (N/t)), 0⟩
  else ⟨atI (table (N+1) m), 0⟩

theorem prepOk (m N k : Nat) (hk : k ≤ N) : (prepare m N).evaluate k = unlim m k := by
  unfold prepare
  dsimp only
  split
  · exact extrapOk _ _ _ _ (periodOk m).1 (periodOk m).2 hk
  · rw [unlim, stable _ (N+1) m (↑k) (by omega) (by omega)]
    simp [atI, readT, show ¬ (k : Int) < 0 by omega]

def fastBisect (a : Array Int) (m n b lo hi : Nat) : Nat :=
  if lo < hi then
    let mid := (lo+hi)/2
    if (b : Int) < evalP a n m mid then fastBisect a m n b lo mid
    else fastBisect a m n b (mid+1) hi
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem fastBisectOk (size m n b lo hi : Nat) (hl : lo ≤ trimRank m n b)
    (hu : trimRank m n b ≤ hi) (h1 : hi ≤ m*n+1) (h2 : hi ≤ size) :
    fastBisect (table size m) m n b lo hi = trimRank m n b := by
  rw [fastBisect]
  split
  ·
    have e := cutoff m n b ((lo+hi)/2) (by omega)
    dsimp only
    rw [evalEq, prodOk _ _ _ _ (by omega)]
    split
    · exact fastBisectOk _ _ _ _ _ _ hl (e.mpr (by omega)) (by omega) (by omega)
    · exact fastBisectOk _ _ _ _ _ _ (by omega) hu h1 h2
  · omega
termination_by hi-lo
decreasing_by all_goals omega

def full (m n b : Nat) : Nat :=
  fastBisect (table (m*n+1) m) m n b 0 (m*n+1)

theorem fullEq (m n b : Nat) : full m n b = trimRank m n b :=
  fastBisectOk _ _ _ _ _ _ (Nat.zero_le _) (cutoffBound m n b) (Nat.le_refl _) (Nat.le_refl _)

def one (m cap : Nat) (a : Array Int) (n b : Nat) : Nat :=
  if m*n ≤ cap then fastBisect a m n b 0 (m*n+1)
  else if (b : Int) < evalP a n m cap then fastBisect a m n b 0 cap
  else full m n b

theorem oneEq (m cap n b : Nat) :
    one m cap (table (cap+1) m) n b = trimRank m n b := by
  rw [one]
  split
  · exact fastBisectOk _ _ _ _ _ _ (Nat.zero_le _) (cutoffBound m n b) (by omega) (by omega)
  · rw [evalEq, prodOk _ _ _ _ (by omega)]
    split
    · exact fastBisectOk _ _ _ _ _ _ (Nat.zero_le _) ((cutoff _ _ _ _ (by omega)).mpr (by omega)) (by omega) (by omega)
    · exact fullEq _ _ _

def batch (m cap : Nat) (jobs : List (Nat × Nat)) : List Nat :=
  let a := table (cap+1) m
  jobs.map fun p => one m cap a p.1 p.2

-- In the dense backend size the shared table for likely lower-tail
-- queries. The exact test in one falls back to a full row as needed.
def limit (m : Nat) (jobs : List (Nat × Nat)) : Nat :=
  let maxn := jobs.foldl (fun v p => max v p.1) 0
  ((4*m-6)*maxn)/10+8

end Rank

-- Choose between dense tabulation and residue-class interpolation
-- using empirical crossover points. Both cover arbitrary integer budgets.
def solve (m : Nat) (jobs : List (Nat × Nat)) : List Nat :=
  if m ≤ 4 || (jobs.length > 85 && m ≥ 7) then
    Rank.batch m (Rank.limit m jobs) jobs
  else Rank.go (Rank.prepare m (Rank.bound m jobs)).evaluate m (0,0,0) (0,0,0) jobs

theorem correct (m : Nat) (jobs : List (Nat × Nat)) : solve m jobs = target m jobs := by
  unfold solve
  split
  · simp [Rank.batch, Rank.oneEq, target]
  · exact Rank.goOk _ _ _ _ _ _ (Nat.le_refl _) (Rank.prepOk _ _)
