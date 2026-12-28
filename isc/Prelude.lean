import Std
abbrev Request := Array (List Int)
def vec (r : Request) (i : Nat) := r[i]?.getD []
def arg (r : Request) (i : Nat) := (vec r i).headD 0
