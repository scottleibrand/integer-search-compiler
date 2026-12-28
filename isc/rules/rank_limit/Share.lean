def demand (r : Request) := RankSDK.sharedShape r (arg r 2).toNat
abbrev prepare := RankSDK.prepare
def consume (r : Request) (data : Array Nat) :=
  lookup r (readShared r (arg r 2).toNat data)

theorem consume_ok (r : Request) (h : guard r = true) (w : Nat) (hw : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r :=
  (lookup_ok r h _ fun i hi => shared_ok r _ w i hw hi).trans (correct r h).symm
