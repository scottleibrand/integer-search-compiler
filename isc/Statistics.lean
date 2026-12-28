import Std
/- Symmetry of the signed-rank update under any commutative two-input
operation, including a rounded average when both arguments are finite.
This proof is independent of C++ storage and vectorization. -/
namespace SignedRank
variable {α : Type} (combine : α → α → α)

def update (p : Int → α) (k i : Int) := combine (p i) (p (i-k))

theorem mirror (comm : ∀ x y, combine x y = combine y x)
    (p : Int → α) (d k : Int) (h : ∀ i, p (d-i) = p i) (i : Int) :
    update combine p k (d+k-i) = update combine p k i := by
  unfold update
  rw [show d+k-i = d-(i-k) by omega, show d-(i-k)-k = d-i by omega,
      h, h, comm]

theorem lookup (p : Int → α) (d i : Int) (h : ∀ j, p (d-j) = p j) :
    p (min i (d-i)) = p i := by
  by_cases e : i ≤ d-i
  · rw [Int.min_eq_left e]
  rw [Int.min_eq_right (by omega), h]

theorem readBound (d k i : Int) (hk : 1 ≤ k) (le : k ≤ d+1)
    (lo : 0 ≤ i) (hi : i ≤ (d+k)/2) :
    0 ≤ min i (d-i) ∧ min i (d-i) ≤ d/2 ∧ (k ≤ i → 0 ≤ i-k ∧ i-k ≤ d/2) := by
  omega

-- Materializing multiple depths never changes the prefixes computed.
def rows (zero : Int → α) : Nat → Int → α
  | 0 => zero
  | j+1 => update combine (rows zero j) (j+1)

theorem symmetric (comm : ∀ x y, combine x y = combine y x)
    (z : Int → α) (hz : ∀ i, z (-i) = z i) (j : Nat) (i : Int) :
    rows combine z j ((j : Int)*(j+1)/2-i) = rows combine z j i := by
  induction j generalizing i with
  | zero => simpa [rows] using hz i
  | succ j ih =>
    have step : ((j : Int)+1)*(j+1+1) = j*(j+1)+2*(j+1 : Int) := by grind
    rw [Int.natCast_succ, step, show ((j : Int)*(j+1) + 2*(j+1))/2 =
        (j : Int)*(j+1)/2+(j+1) by omega]
    exact mirror combine comm _ _ _ ih i

#print axioms symmetric
end SignedRank

namespace PairOrder
-- Counting identical comparison outcomes with their multiplicities.
def tally (p : α → Bool) (xs : List α) := (xs.filter p).length

theorem group (p : α → Bool) (x : α) (k : Nat) (xs : List α) :
    tally p (List.replicate k x ++ xs) =
    (if p x then k else 0) + tally p xs := by
  induction k with
  | zero => simp
  | succ k ih =>
    unfold tally at *
    cases e : p x <;> simp [List.replicate_succ, e] at * <;> omega

theorem flip (x y : Int) :
    (if x > y then 1 else 0) + (if x = y then 1 else 0) +
    (if y > x then 1 else 0) = (1 : Nat) := by grind
end PairOrder
