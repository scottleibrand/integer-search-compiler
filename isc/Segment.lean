import Bridge

/- Minimum-cost segmentation on a finite grid. Endpoints are stored newest
first (including the terminal point), sharing tails across the DP table. -/
namespace Segment
abbrev Cost := Nat → Nat → Nat
structure Plan where
  bits : Nat
  ends : List Nat
  deriving Inhabited

def empty : Plan := ⟨0, []⟩
def extend (c : Cost) (i j : Nat) (p : Plan) : Plan :=
  ⟨p.bits + c i j, j :: p.ends⟩

inductive Path (c : Cost) (w : Nat) : Nat → Plan → Prop where
  | start : Path c w 0 empty
  | edge {i j p} : Path c w i p → i < j → j ≤ i + w →
      Path c w j (extend c i j p)

def best (p q : Plan) := if p.bits ≤ q.bits then p else q

def scan (c : Cost) (a : Array Plan) (j lo : Nat) : Nat → Plan
  | 0 => extend c lo j a[lo]!
  | k+1 => best (scan c a j lo k) (extend c (lo+k+1) j a[lo+k+1]!)

def table (c : Cost) (w : Nat) : Nat → Array Plan
  | 0 => #[empty]
  | n+1 =>
    let a := table c w n
    let lo := n+1-w
    a.push (scan c a (n+1) lo (n-lo))

def solve (c : Cost) (w n : Nat) := (table c w n)[n]!

def Opt (c : Cost) (w j : Nat) (p : Plan) : Prop :=
  Path c w j p ∧ ∀ q, Path c w j q → p.bits ≤ q.bits

theorem scan_ok (c : Cost) (a : Array Plan) (j lo k : Nat) :
    let f := fun i => extend c i j a[i]!
    let r := scan c a j lo k
    (∃ i, lo ≤ i ∧ i ≤ lo+k ∧ r = f i) ∧
      ∀ i, lo ≤ i → i ≤ lo+k → r.bits ≤ (f i).bits := by
  induction k with
  | zero =>
    refine ⟨⟨lo, by omega, by omega, rfl⟩, ?_⟩
    intro i h₁ h₂
    obtain rfl : i = lo := by omega
    exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨⟨i, hi, hi', he⟩, hmin⟩ := ih
    dsimp only
    rw [scan, best]
    split
    · rename_i h
      refine ⟨⟨i, hi, by omega, he⟩, ?_⟩
      intro x hx hx'
      by_cases e : x = lo+k+1
      · subst x; exact h
      exact hmin x hx (by omega)
    · rename_i h
      refine ⟨⟨lo+k+1, by omega, by omega, rfl⟩, ?_⟩
      intro x hx hx'
      by_cases e : x = lo+k+1
      · subst x; exact Nat.le_refl _
      exact Nat.le_trans (Nat.le_of_not_ge h) (hmin x hx (by omega))

theorem table_ok (c : Cost) (w : Nat) (hw : 0 < w) (n : Nat) :
    (table c w n).size = n+1 ∧ ∀ i, i ≤ n → Opt c w i (table c w n)[i]! := by
  induction n with
  | zero =>
    refine ⟨rfl, ?_⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    change Opt c w 0 empty
    refine ⟨.start, ?_⟩
    intro q _
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨sz, prev⟩ := ih
    rw [table]
    refine ⟨by simp [sz], ?_⟩
    intro j hj
    by_cases h : j ≤ n
    · have hj' : j < (table c w n).size := by omega
      simpa [getElem!_pos, hj', Array.getElem_push, sz, show j < n+1 by omega,
        show j < n+1+1 by omega] using prev j h
    obtain rfl : j = n+1 := by omega
    dsimp only
    simp only [getElem!_pos, Array.size_push, sz, Nat.lt_succ_self, Array.getElem_push]
    simp
    obtain ⟨⟨i, hi, hi', he⟩, hmin⟩ :=
      scan_ok c (table c w n) (n+1) (n+1-w) (n-(n+1-w))
    constructor
    · rw [he]
      exact .edge (prev i (by omega)).1 (by omega) (by omega)
    · intro q hq
      cases hq with
      | edge hp lt le =>
        rename_i x p
        apply Nat.le_trans (hmin x (by omega) (by omega))
        exact Nat.add_le_add_right ((prev x (by omega)).2 p hp) _

theorem optimal (c : Cost) (w n : Nat) (hw : 0 < w) :
    Opt c w n (solve c w n) := (table_ok c w hw n).2 n (by omega)
end Segment
#print axioms Segment.optimal

namespace Bridge
/-- Accept only a strictly smaller representation. Correctness is required
    only on that branch. The baseline is always available. -/
def smaller {A B R : Type} (base alt : A → B) (size : B → Nat) (decode : B → R)
    (ok : ∀ a, size (alt a) < size (base a) → decode (alt a) = decode (base a)) :
    Step A B R (fun a => decode (base a)) decode where
  run a := if size (alt a) < size (base a) then some (alt a) else none
  sound := by
    intro a b h
    split at h
    · cases h
      exact ok _ ‹_›
    · contradiction

def keep (base alt : ByteArray) : ByteArray :=
  if alt.size < base.size then alt else base

theorem keep_size (base alt : ByteArray) :
    (keep base alt).size = min base.size alt.size := by
  unfold keep
  split <;> omega

theorem keep_sound {A R : Type} (base alt : A → ByteArray) (decode : ByteArray → R)
    (ok : ∀ a, (alt a).size < (base a).size → decode (alt a) = decode (base a))
    (a : A) : decode (keep (base a) (alt a)) = decode (base a) := by
  unfold keep
  split
  · rename_i h
    exact (smaller base alt ByteArray.size decode ok).sound a (alt a) (by
      simp [smaller, h])
  · rfl
end Bridge
#print axioms Bridge.keep_sound
#print axioms Bridge.keep_size

namespace Segment
variable {T H : Type} [Inhabited H]

def tiles (xs : Array T) (step n : Nat) (hist : Array T → H) : Array H :=
  (Array.range n).map fun i => hist (xs.extract (i*step) ((i+1)*step))

def total (a : Array H) (merge : H → H → H) (zero : H) (i : Nat) : Nat → H
  | 0 => zero
  | k+1 => if k = 0 then a[i]! else merge (total a merge zero i k) a[i+k]!

/-- A histogram law on concatenated inputs suffices. No cancellation,
    subtraction or associativity hypothesis on arbitrary summaries. -/
theorem total_eq (xs : Array T) (step n : Nat) (hist : Array T → H)
    (merge : H → H → H) (law : ∀ a b, hist (a ++ b) = merge (hist a) (hist b))
    (i k : Nat) (h : i+k ≤ n) :
    total (tiles xs step n hist) merge (hist #[]) i k =
      hist (xs.extract (i*step) ((i+k)*step)) := by
  induction k with
  | zero => rw [total, Nat.add_zero, Array.extract_eq_empty_of_le (Nat.min_le_left _ _)]
  | succ k ih =>
    have get (j : Nat) (hj : j < n) :
        (tiles xs step n hist)[j]! = hist (xs.extract (j*step) ((j+1)*step)) := by
      simp [tiles, getElem!_pos, hj]
    rw [total]
    split
    · subst k; exact get i (by omega)
    rw [ih (by omega), get _ (by omega), ← law, Array.extract_append_extract,
      Nat.min_eq_left (Nat.mul_le_mul_right _ (by omega)),
      Nat.max_eq_right (Nat.mul_le_mul_right _ (by omega))]
    rfl
end Segment
#print axioms Segment.total_eq
