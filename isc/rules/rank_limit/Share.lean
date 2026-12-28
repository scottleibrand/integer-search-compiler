def demand (r : Request) := RankSDK.shape r (arg r 2).toNat
abbrev prepare := RankSDK.prepare
abbrev consume := lookup

theorem consume_ok (r : Request) (h : guard r = true) (w : Nat) (hw : (demand r).2 ≤ w) :
    consume r (prepare (demand r).1 w) = fast r :=
  (lookup_ok r h w hw).trans (correct r h).symm
