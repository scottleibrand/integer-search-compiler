def reference (r : Request) : Int :=
  (((List.range (arg r 0).toNat).map fun i => i*i).sum : Nat)
