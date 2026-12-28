def series (n : Nat) (a b : Int) :=
  ((List.range n).map fun (i : Nat) => a * (i : Int) + b).sum

def reference (r : Request) : Int :=
  series (arg r 0).toNat (arg r 1) (arg r 2)
