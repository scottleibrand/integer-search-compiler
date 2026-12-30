import Std

/- The input is a column partitioned into tie blocks in increasing value
   order. Project to one group: true means that row belongs to it. -/
namespace SparseRanks

def positions (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => positions p n + (p+n+1)

-- Dividing the sum of positions by t gives the midrank for t > 0.
theorem midrank (p t : Nat) :
    2 * positions p t = t * (2*p+t+1) := by
  induction t with
  | zero => simp [positions]
  | succ t ih =>
    rw [positions, Nat.mul_add, ih]
    grind

def expand (p : Nat) : List (List Bool) → List Nat
  | [] => []
  | b::bs =>
    (b.filter id).map (fun _ => (p+1) + (p+b.length)) ++ expand (p+b.length) bs

def compress (b : List Bool) := (b.length, (b.filter id).length)

def grouped (p : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (t,g)::bs => g*(2*p+t+1) + grouped (p+t) bs

theorem ranks (bs : List (List Bool)) (p : Nat) :
    grouped p (bs.map compress) = (expand p bs).sum := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, compress, grouped, expand, List.sum_append, ih]
    have h (l : List Bool) (x : Nat) :
        (l.map (fun _ => x)).sum = l.length*x := by
      induction l with
      | nil => simp
      | cons a l i => simp [i, Nat.succ_mul, Nat.add_comm]
    rw [h, show p+1+(p+b.length) = 2*p+b.length+1 by omega]

-- Implicit zeros and explicit zeros both remain in the initial bucket.
theorem zeros (n : Nat) (values : List Bool)
    (size : values.length ≤ n) :
    n - (values.filter id).length =
    (n-values.length) + (values.filter (!·)).length := by
  have h : (values.filter id).length + (values.filter (!·)).length =
      values.length := by
    clear size
    induction values with
    | nil => rfl
    | cons a l ih => cases a <;> simp [List.filter] <;> omega
  omega

def penalty (t : Nat) := t^3-t

theorem ties (bs : List (List Bool)) :
    ((bs.map compress).map (fun z => penalty z.1)).sum =
    (bs.map (fun b => penalty b.length)).sum := by
  simp [List.map_map, Function.comp_def, compress]

-- A zero-sized placeholder inserted at the position of absent zeros
-- changes neither ranks nor correction.
theorem empty (bs : List (Nat × Nat)) (p : Nat) :
    grouped p ((0,0)::bs) = grouped p bs ∧ penalty 0 = 0 := by
  simp [grouped, penalty]
end SparseRanks
#print axioms SparseRanks.midrank
#print axioms SparseRanks.ranks
#print axioms SparseRanks.zeros
#print axioms SparseRanks.ties
#print axioms SparseRanks.empty

namespace SparseRanks

-- Inductive accumulator bounds for any prefix p followed by a tie of
-- size t. g is the number of entries from one group in this tie.
theorem stepBounds (p t g ranks2 ties : Nat) (hg : g ≤ t)
    (hr : ranks2 ≤ p*(p+1)) (ht : ties ≤ p^3) :
    ranks2 + g*(2*p+t+1) ≤ (p+t)*(p+t+1) ∧
    ties + penalty t ≤ (p+t)^3 := by
  constructor
  · have a := Nat.mul_le_mul_right (2*p+t+1) hg
    have b : p*(p+1) + t*(2*p+t+1) = (p+t)*(p+t+1) := by grind
    omega
  · have a : penalty t ≤ t^3 := Nat.sub_le _ _
    have b : (p+t)^3 = p^3+t^3+3*p*t*(p+t) := by grind
    omega

theorem storage (n r c : Nat) (hn : n ≤ 200000)
    (hr : r ≤ n*(n+1)) (hc : c ≤ n^3) :
    r < 2^53 ∧ c < 2^53 ∧ n^3 < 2^63 := by
  have a : n*(n+1) ≤ 200000*200001 := Nat.mul_le_mul hn (Nat.succ_le_succ hn)
  have b := Nat.pow_le_pow_left hn 3
  omega
end SparseRanks
#print axioms SparseRanks.stepBounds
#print axioms SparseRanks.storage
