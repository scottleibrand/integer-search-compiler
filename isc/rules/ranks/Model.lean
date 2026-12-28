open RankSDK

def reference (r : Request) : Int :=
  raw (arg r 0).toNat (arg r 1).toNat (arg r 2)
