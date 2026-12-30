open PastaLean.User.Root
theorem routes_verified : routed = delayed := by
  compose_route routed using [PairProof.python_ok, PairProof.dispatch_ok]
#print axioms routes_verified
