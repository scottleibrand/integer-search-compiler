open RankSDK

def first (stop budget : Int) (f : Nat → Nat) : Int :=
  (((List.range stop.toNat).find? fun k => decide (budget < (f k : Int))).map Int.ofNat).getD stop

def reference (r : Request) :=
  first (arg r 2) (arg r 3) fun k => raw (arg r 0).toNat (arg r 1).toNat k
