def demand (r : Request) := ((vec r 0, vec r 1), (vec r 0).length + (vec r 1).length)
def prepare (key : List Int × List Int) (_ : Nat) :=
  (key.1.mergeSort up, key.2.mergeSort down, key.2.length)
def consume (r : Request) (data : List Int × List Int × Nat) : Int :=
  sweep (arg r 2) data.1 data.2.1 data.2.2 0

theorem consume_ok (r : Request) (_ : guard r = true) (w : Nat) (_ : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r := rfl
