def row (k : Int) (ys : List Int) (x : Int) :=
  (ys.filter fun y => decide (x+y ≤ k)).length

def count (k : Int) (xs ys : List Int) := (xs.map (row k ys)).sum

def reference (r : Request) : Int := count (arg r 2) (vec r 0) (vec r 1)
