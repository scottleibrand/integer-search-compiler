-- Faulhaber's formula for p=2, with zero-based endpoints.
def guard (r : Request) := decide (arg r 0 ≥ 0)

def fast (r : Request) : Int :=
  let n := arg r 0
  n * (n-1) * (2*n-1) / 6

theorem identity (n : Nat) :
    6 * (↑(((List.range n).map fun i => i*i).sum : Nat) : Int) =
    n * ((n : Int)-1) * (2*(n : Int)-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Int.natCast_add,
      Int.natCast_mul, Int.natCast_one]
    grind

theorem correct (r : Request) (h : guard r = true) : fast r = reference r := by
  have eq := identity (arg r 0).toNat
  rw [Int.toNat_of_nonneg (of_decide_eq_true h)] at eq
  unfold fast reference
  dsimp only
  rw [← eq]
  omega
