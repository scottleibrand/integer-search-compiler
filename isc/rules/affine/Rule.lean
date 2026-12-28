def guard (_ : Request) := true

def closed (n : Nat) (a b : Int) : Int :=
  (n * (a * ((n : Int) - 1) + 2*b)) / 2

def fast (r : Request) := closed (arg r 0).toNat (arg r 1) (arg r 2)

theorem formula (n : Nat) (a b : Int) :
    2 * series n a b = n * (a * ((n : Int) - 1) + 2*b) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have step : series (n+1) a b = series n a b + (a * (n : Int) + b) := by
      simp [series, List.range_succ]
    rw [step, Int.mul_add, ih, Int.natCast_succ]
    grind

theorem correct (r : Request) (_ : guard r = true) : fast r = reference r := by
  unfold fast reference closed
  rw [← formula]
  omega
