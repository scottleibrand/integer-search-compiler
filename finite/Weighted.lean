import Std

/- Binary windows for the number of nonnegative integer vectors of a fixed
weighted sum. A list position is a distinct coordinate, even for equal weights. -/
namespace Weighted

def bump : List Nat → List Nat
  | [] => []
  | x::xs => (x+1)::xs

-- Enumerate by a zero first coordinate or by removing one copy.
def vectors (ws : List Nat) (k : Int) : List (List Nat) :=
  match ws with
  | [] => if k = 0 then [[]] else []
  | w::tail => (vectors tail k).map (0 :: ·) ++
      if 0 < w ∧ (w : Int) ≤ k then (vectors (w::tail) (k-w)).map bump else []
termination_by (ws.length, k.toNat)
decreasing_by all_goals simp_wf <;> omega

def ways (ws : List Nat) (k : Int) := (vectors ws k).length

theorem neg (ws : List Nat) (k : Int) (h : k < 0) : ways ws k = 0 := by
  induction ws with
  | nil => simp [ways, vectors, show k ≠ 0 by omega]
  | cons w tail ih =>
    unfold ways at *
    rw [vectors]
    simp [ih, show ¬ (w : Int) ≤ k by omega]

theorem zero (ws : List Nat) : ways ws 0 = 1 := by
  induction ws with
  | nil => simp [ways, vectors]
  | cons w tail ih =>
    unfold ways at *
    rw [vectors]
    split
    · omega
    · simp [ih]

theorem step (w : Nat) (ws : List Nat) (hw : 0 < w) (k : Int) :
    ways (w::ws) k = ways ws k + ways (w::ws) (k-w) := by
  by_cases h : (w : Int) ≤ k
  · unfold ways
    rw [vectors]
    simp [hw,h]
  · rw [neg _ (k-w) (by omega)]
    unfold ways
    rw [vectors]
    simp [h]

-- Multiply by the factors (1 + x^w). Each term chooses the low bit
-- of one coordinate. Work with integer indices and zero on negative input.
def expand : List Nat → (Int → Nat) → Int → Nat
  | [], f, j => f j
  | w::ws, f, j => expand ws f j + expand ws f (j-w)

def twice (f : Int → Nat) (j : Int) := if j % 2 = 0 then f (j/2) else 0

theorem linear (ws : List Nat) (f g : Int → Nat) (d : Int)
    (h : ∀ j, f j = g j + f (j-d)) (i : Int) :
    expand ws f i = expand ws g i + expand ws f (i-d) := by
  induction ws generalizing i with
  | nil => exact h i
  | cons w ws ih =>
    simp only [expand]
    rw [ih i, ih (i-w), show i-↑w-d = i-d-↑w by omega]
    omega

theorem split_bits (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) (i : Int) :
    expand ws (twice (ways ws)) i = ways ws i := by
  induction ws generalizing i with
  | nil =>
    simp only [expand, twice, ways, vectors]
    by_cases z : i = 0
    · simp [z]
    · split
      · simp [show i/2 ≠ 0 by omega]
      · simp
  | cons w ws ih =>
    have hw := pos w (by simp)
    let f := twice (ways (w::ws))
    have base (j : Int) : f j = twice (ways ws) j + f (j-2*w) := by
      unfold f twice
      rw [show (j-2*(w:Int))%2 = j%2 by omega, show (j-2*(w:Int))/2 = j/2-w by omega]
      split
      · exact step w ws hw _
      · rfl
    have recu (j : Int) : expand ws f j = ways ws j + expand ws f (j-2*w) := by
      rw [linear ws _ _ _ base, ih (fun v h => pos v (by simp [h]))]
    let rec solve (j : Int) : expand ws f j + expand ws f (j-w) = ways (w::ws) j := by
      by_cases h : j < 0
      · have small (vs : List Nat) (k : Int) (hk : k < 0) : expand vs f k = 0 := by
          induction vs generalizing k with
          | nil =>
            simp only [expand, f, twice]
            split
            · exact neg _ _ (by omega)
            · rfl
          | cons a vs hv => rw [expand, hv _ hk, hv _ (by omega), Nat.zero_add]
        rw [small _ _ h, small _ _ (by omega), neg _ _ h, Nat.zero_add]
      rw [recu j, step w ws hw j]
      have prev := solve (j-w)
      rw [show j-↑w-↑w = j-2*↑w by omega] at prev
      omega
    termination_by (j+1).toNat
    decreasing_by omega
    exact solve i

-- Within a window, equality of every input which could contribute is sufficient.
theorem local_expand (ws : List Nat) (f g : Int → Nat) (i : Int)
    (agree : ∀ j, i-ws.sum ≤ j → j ≤ i → f j = g j) : expand ws f i = expand ws g i := by
  induction ws generalizing i with
  | nil => exact agree i (by simp) (by omega)
  | cons w ws ih =>
    simp only [List.sum_cons, Int.natCast_add] at agree
    rw [expand, expand, ih i (fun j lo hi => agree j (by omega) hi),
      ih (i-w) (fun j lo hi => agree j (by omega) (by omega))]

def Valid (ws : List Nat) (t : Int) (row : Int → Nat) : Prop :=
  ∀ i : Int, 0 ≤ i → i < ws.sum → row i = ways ws (t-ws.sum+1+i)

def advance (ws : List Nat) (b : Int) (row : Int → Nat) (i : Int) :=
  expand ws (twice row) (ws.sum-1+b+i : Int)

theorem start (ws : List Nat) :
    Valid ws 0 (fun j => if j+1 = ws.sum then 1 else 0) := by
  intro i lo hi
  dsimp only
  split
  · rw [show (0 : Int)-↑ws.sum+1+i = 0 by omega, zero]
  · exact (neg _ _ (by omega)).symm

theorem next (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) (t b : Int)
    (bit : b = 0 ∨ b = 1) (row : Int → Nat) (valid : Valid ws t row) :
    Valid ws (2*t+b) (advance ws b row) := by
  intro i lo hi
  let off : Int := 2*(t-ws.sum+1)
  let goal : Int := 2*t+b-ws.sum+1+i
  have shift (xs : List Nat) (j : Int) :
      expand xs (fun k => twice (ways ws) (k+off)) j = expand xs (twice (ways ws)) (j+off) := by
    induction xs generalizing j with
    | nil => rfl
    | cons a xs ih =>
      rw [expand, expand, ih j, ih (j-a), show j-↑a+off = j+off-↑a by omega]
  unfold advance
  rw [← split_bits ws pos goal, show goal = (ws.sum-1+b+i : Int)+off by omega,
      ← shift]
  apply local_expand
  intro j low high
  unfold twice
  rw [show (j+off)%2 = j%2 by omega]
  split
  · rw [valid (j/2) (by omega) (by omega), show (j+off)/2 = t-↑ws.sum+1+j/2 by omega]
  · rfl

#print axioms split_bits
theorem expand_bound (ws : List Nat) (f : Int → Nat) (bound : Nat)
    (ok : ∀ i, f i ≤ bound) (j : Int) : expand ws f j ≤ bound * 2^ws.length := by
  induction ws generalizing j with
  | nil => simpa [expand] using ok j
  | cons w ws ih =>
    rw [expand, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact Nat.add_le_add (ih j) (ih (j-w))

-- After l input bits at most 2^(d*l) terms contribute. Zero padding
-- outside the live window also satisfies this invariant.
theorem advance_bound (ws : List Nat) (l : Nat) (b : Int) (row : Int → Nat)
    (ok : ∀ i, row i ≤ 2^(ws.length*l)) (i : Int) :
    advance ws b row i ≤ 2^(ws.length*(l+1)) := by
  rw [Nat.mul_succ, Nat.pow_add]
  apply expand_bound
  intro j
  unfold twice
  split
  · apply ok
  · exact Nat.zero_le _

theorem width_ok (ws : List Nat) (l bits v : Nat)
    (bound : v ≤ 2^(ws.length*l)) (h : ws.length*l < bits) : v < 2^bits :=
  Nat.lt_of_le_of_lt bound (Nat.pow_lt_pow_right (by decide) h)

#print axioms advance_bound
-- Write digits least significant first. Recursion processes the tail
-- before the head, so the most significant bit is applied first.
def bit (b : Bool) : Int := if b then 1 else 0

def target : List Bool → Int
  | [] => 0
  | b::bs => 2*target bs + bit b

def compute (ws : List Nat) : List Bool → Int → Nat
  | [] => fun j => if j+1 = ws.sum then 1 else 0
  | b::bs => advance ws (bit b) (compute ws bs)

theorem all_bits (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) (bs : List Bool) :
    Valid ws (target bs) (compute ws bs) := by
  induction bs with
  | nil => exact start ws
  | cons b bs ih =>
    exact next ws pos _ _ (by cases b <;> simp [bit]) _ ih

theorem lookup (ws : List Nat) (pos : ∀ w ∈ ws, 0 < w) (bs : List Bool)
    (offset : Nat) (h : offset < ws.sum) :
    compute ws bs (ws.sum-1-offset : Int) = ways ws (target bs-offset) := by
  rw [all_bits ws pos bs _ (by omega) (by omega)]
  congr 1
  omega

theorem size_bound (ws : List Nat) (bs : List Bool) (j : Int) :
    compute ws bs j ≤ 2^(ws.length*bs.length) := by
  induction bs generalizing j with
  | nil => simp [compute]; split <;> omega
  | cons b bs ih => exact advance_bound ws bs.length (bit b) _ ih j

#print axioms lookup
#print axioms size_bound
#print axioms width_ok
#print axioms next

-- Characterize the enumeration independently of its recursion.
def dot : List Nat → List Nat → Nat
  | w::ws, x::xs => w*x + dot ws xs
  | _, _ => 0

theorem mem (ws : List Nat) (k : Int) (pos : ∀ w ∈ ws, 0 < w) (v : List Nat) :
    v ∈ vectors ws k ↔ v.length = ws.length ∧ ↑(dot ws v) = k := by
  induction ws, k using vectors.induct generalizing v with
  | case1 => simp [vectors, dot]
  | case2 k h => simp [vectors, h, dot, Ne.symm h]
  | case3 k w tail ih child =>
    have hw := pos w (by simp)
    have ht := ih (fun z hz => pos z (by simp [hz]))
    rw [vectors, List.mem_append]
    have empty (xs : List (List Nat)) : [] ∈ xs.map bump ↔ [] ∈ xs := by
      rw [List.mem_map]
      constructor
      · rintro ⟨_|⟨a,as⟩, h, e⟩
        · exact h
        · simp [bump] at e
      · exact fun h => ⟨[], h, rfl⟩
    cases v with
    | nil =>
      split
      · rename_i h
        simp [empty, child h pos]
      · simp
    | cons x xs =>
      cases x with
      | zero =>
        have no (l : List (List Nat)) : 0::xs ∉ l.map bump := by
          simp only [List.mem_map]
          rintro ⟨_|⟨a,as⟩, _, e⟩ <;> simp [bump] at e
        split <;> simp [no, ht, dot]
      | succ x =>
        have prev (l : List (List Nat)) : (x+1)::xs ∈ l.map bump ↔ x::xs ∈ l := by
          rw [List.mem_map]
          constructor
          · rintro ⟨_|⟨a,as⟩, h, e⟩
            · simp [bump] at e
            · simp [bump] at e
              simp [← e.1, ← e.2, h]
          · exact fun h => ⟨x::xs,h,rfl⟩
        split
        · rename_i h
          simp [prev, child h pos, dot, Nat.mul_succ]
          omega
        · simp [dot, Nat.mul_succ]
          have : 0 ≤ (w : Int) * ↑x := by rw [← Int.natCast_mul]; omega
          omega

private theorem map_unique (f : List Nat → List Nat) (inj : ∀ x y, f x = f y → x = y)
    (xs : List (List Nat)) (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih tail⟩
    intro eq
    obtain ⟨y, hy, he⟩ := List.mem_map.mp eq
    exact no (inj y x he ▸ hy)

theorem unique (ws : List Nat) (k : Int) : (vectors ws k).Nodup := by
  induction ws, k using vectors.induct with
  | case1 => simp [vectors]
  | case2 k h => simp [vectors, h]
  | case3 k w tail ih child =>
    rw [vectors, List.nodup_append]
    refine ⟨map_unique _ (by simp) _ ih, ?_⟩
    split
    · rename_i h
      refine ⟨map_unique _ ?_ _ (child h), ?_⟩
      · intro x y
        cases x <;> cases y <;> simp [bump]
      · intro a ha b hb
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
        cases y <;> simp [bump]
    · simp

#print axioms mem
#print axioms unique
end Weighted
