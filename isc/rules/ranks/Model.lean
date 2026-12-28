-- Enumerate zero-based ranks by including zero first, then skipping it.
def includeFirst (l : List Nat) := 0 :: l.map Nat.succ
def skipFirst (l : List Nat) := l.map Nat.succ

def picks : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | m+1, 0 => (picks m 0).map includeFirst
  | m+1, n+1 => (picks m (n+1)).map includeFirst ++
                (picks (m+1) n).map skipFirst
termination_by m n => m+n

def base (m : Nat) := m*(m-1)/2
def raw (m n : Nat) (k : Int) :=
  ((picks m n).filter fun s => decide ((s.sum : Int) - ↑(base m) ≤ k)).length

def reference (r : Request) : Int :=
  raw (arg r 0).toNat (arg r 1).toNat (arg r 2)
