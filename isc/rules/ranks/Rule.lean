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
def next (prev : Array Nat) (m n len : Nat) :=
  len.fold (fun j _ (a : Array Nat) =>
    a.push (prev[j]?.getD 0 + (if m+1 ≤ j then a[j-(m+1)]?.getD 0 else 0)
      - (if n+(m+1) ≤ j then prev[j-(n+(m+1))]?.getD 0 else 0))) #[]

def table (m n len : Nat) :=
  m.fold (fun i _ a => next a i n len) (Array.replicate len 1)

theorem prefixOK (m n len : Nat) : ∀ j < len,
    (table m n len)[j]? = some (countLE m n j) := by
  induction m with
  | zero => intro j h; simp [table, h, countLE]
  | succ m ih =>
    let prev := table m n len
    have aux (l : Nat) (hl : l ≤ len) :
        (next prev m n l).size = l ∧
        ∀ j < l, (next prev m n l)[j]? = some (countLE (m+1) n j) := by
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
          have low : (if m+1 ≤ t then (next prev m n t)[t-(m+1)]?.getD 0 else 0) =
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

def guard (r : Request) :=
  let m := arg r 0
  let n := arg r 1
  let k := arg r 2
  decide (0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ k ∧ (min (min m n) k + 1)*(k+1) ≤ 2000000)

def fast (r : Request) : Int :=
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  let k := (arg r 2).toNat
  ((table (min (min m n) k) (max m n) (k+1))[k]?.getD 0 : Nat)

theorem correct (r : Request) (h : guard r = true) : fast r = reference r := by
  simp only [guard, decide_eq_true_eq] at h
  unfold fast reference
  simp only [prefixOK _ _ _ _ (Nat.lt_succ_self _), Option.getD_some, certified,
    enumerated, enumerate, Int.toNat_of_nonneg h.2.2.1]
