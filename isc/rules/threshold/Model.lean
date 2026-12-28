def hit (a b k : Int) (i : Nat) := decide (k ≤ a * (i : Int) + b)

def reference (r : Request) : Int :=
  let n := arg r 0
  let xs := List.range n.toNat
  ((xs.find? (hit (arg r 1) (arg r 2) (arg r 3))).map Int.ofNat).getD n
