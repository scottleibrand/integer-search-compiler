import Std

/- Exact range joins. The tables, domains, score bounds and plan used by a
   native caller are inputs to these lemmas, not generated from C++. -/
namespace Ranges

theorem normalize (a b l r c : Int) :
    a + b ≤ c ↔ (a - l) + (b - r) ≤ c - l - r := by omega

theorem reflect (x m b : Int) : m-x ≤ b ↔ m-b ≤ x := by omega

theorem reject (x y c : Int) (hy : 0 ≤ y) (h : c-x < 0) : ¬ x+y ≤ c := by omega

theorem bulk (x y d a b : Int) (hy : 0 ≤ y) (hd : y ≤ d) (h : a ≤ x) (hh : x+d ≤ b) :
    a ≤ x+y ∧ x+y ≤ b := by omega

theorem outside (x y d a b : Int) (hy : 0 ≤ y) (hd : y ≤ d)
    (h : b < x ∨ x+d < a) : ¬ (a ≤ x+y ∧ x+y ≤ b) := by omega

-- Sorted breakpoints create a constant mask between consecutive values.
theorem sameMask (v a b c : Int) (h : a ≤ b) (h' : b < c) (gap : v ≤ a ∨ c ≤ v) :
    v ≤ b ↔ v ≤ a := by omega

theorem bucket (x y r s m n : Nat) (h : y = r) (e : n = s) :
    (max x y, m+n) = (max x r, m+s) := by rw [h,e]

-- When the left x-coordinate descends, additions and removals are monotone.
theorem advance (old new right lo hi : Nat) (order : new ≤ old) (bounds : lo ≤ hi) :
    (old + right ≤ hi → new + right ≤ hi) ∧
    (old + right < lo → new + right < lo) ∧
    (new + right < lo → new + right ≤ hi) := by omega

theorem vertical (a b p y : Nat) :
    (a ≤ p+y ∧ p+y ≤ b) ↔ p ≤ b ∧ a-p ≤ y ∧ y ≤ b-p := by omega

abbrev Pt := Nat × Nat
def hit (a b p q : Pt) : Bool :=
  decide (a.1 ≤ p.1 + q.1 ∧ p.1 + q.1 ≤ b.1 ∧ a.2 ≤ p.2 + q.2 ∧ p.2 + q.2 ≤ b.2)

def strip (a b p : Pt) (qs : List Pt) :=
  qs.filter (fun q => decide (a.1 ≤ p.1+q.1 ∧ p.1+q.1 ≤ b.1))

def row (a b p : Pt) (qs : List Pt) : Nat :=
  let live := strip a b p qs
  let top := live.countP (fun q => decide (p.2+q.2 ≤ b.2))
  let bot := live.countP (fun q => decide (p.2+q.2 < a.2))
  top - bot

theorem counts (a b p : Pt) (qs : List Pt) (order : a.2 ≤ b.2) :
    (strip a b p qs).countP (fun q => decide (p.2+q.2 ≤ b.2)) =
    qs.countP (hit a b p) + (strip a b p qs).countP (fun q => decide (p.2+q.2 < a.2)) := by
  induction qs with
  | nil => simp [strip]
  | cons q qs ih =>
    simp only [strip, List.filter_cons] at *
    have e : hit a b p q = decide ((a.1 ≤ p.1+q.1 ∧ p.1+q.1 ≤ b.1) ∧
          (a.2 ≤ p.2+q.2 ∧ p.2+q.2 ≤ b.2)) := by simp [hit, and_assoc]
    simp at ih
    by_cases hx : a.1 ≤ p.1+q.1 ∧ p.1+q.1 ≤ b.1
    · simp [List.countP_cons, e, ih, hx]
      repeat' first | omega | split
    · simp [e, ih, hx]

theorem sweep (a b p : Pt) (qs : List Pt) (order : a.2 ≤ b.2) :
    row a b p qs = qs.countP (hit a b p) := by
  unfold row
  dsimp
  rw [counts a b p qs order]
  omega

theorem joined (a b : Pt) (ps qs : List Pt) (order : a.2 ≤ b.2) :
    (ps.map (fun p => row a b p qs)).sum =
    (ps.flatMap (fun p => qs.map (fun q => (p,q)))).countP
      (fun pair => hit a b pair.1 pair.2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.countP_append]
    simp [List.countP_map, sweep _ _ _ _ order, Function.comp_def]

-- Exact two-sided max statistic. A root certificate requires both adjacent
-- squares. Equality is retained in the tail, including on perfect squares.
theorem cutoff (v s den num k : Nat) (lo : k*k*den < num)
    (hi : num ≤ (k+1)*(k+1)*den) (hs : v*v*den = s) :
    s < num ↔ v ≤ k := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    have e : k+1 ≤ v := by omega
    have m := Nat.mul_le_mul_right den (Nat.mul_le_mul e e)
    omega
  · intro h
    have m := Nat.mul_le_mul_right den (Nat.mul_le_mul h h)
    omega

#print axioms joined
#print axioms cutoff
#print axioms advance
#print axioms bulk
#print axioms sameMask
end Ranges

namespace Ranges

-- Work in the signed coordinates after the choice of orientation.
-- Positive tail loss is a sum of nonnegative integers, one per dataset.
theorem loss (xs : List Int) :
    (xs.map Int.natAbs).sum = ((xs.sum + 2 * (xs.map (fun v => max 0 (-v))).sum).toNat) ∧
    ((xs.map Int.natAbs).sum : Int) = xs.sum + 2 * (xs.map (fun v => max 0 (-v))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.natCast_add]
    omega

theorem gap (full limit spent : Nat) (h : limit < full) :
    (limit : Int) < (full : Int) - 2 * spent ↔ spent ≤ (full-limit-1)/2 := by omega

theorem truncate (b p q : Pt) :
    hit (0,0) b p q = true →
      p.1 ≤ b.1 ∧ p.2 ≤ b.2 ∧ q.1 ≤ b.1 ∧ q.2 ≤ b.2 := by
  simp [hit]
  omega

-- Symmetry maps the two orientations of each marginal onto each other.
-- For inclusion-exclusion split their intersection into aligned and opposed.
theorem unionSize (all left right aligned opposed : Nat)
    (h : all + (2*aligned+2*opposed) = 2*left+2*right) :
    all = 2 * (left+right-aligned-opposed) := by omega

#print axioms loss
#print axioms gap
#print axioms truncate
#print axioms unionSize
end Ranges
