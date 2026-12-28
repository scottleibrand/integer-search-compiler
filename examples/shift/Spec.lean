import Std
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

def trimRank (m n b : Nat) :=
  ((List.range (m*n+1)).find? fun (i : Nat) => decide (b < raw m n i)).getD (m*n+1)

def target (m : Nat) (jobs : List (Nat × Nat)) :=
  jobs.map fun p => trimRank m p.1 p.2
