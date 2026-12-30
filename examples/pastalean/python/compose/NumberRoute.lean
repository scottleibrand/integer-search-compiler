open PastaLean.User.Root
theorem numeric_verified : numeric = loop := by
  compose_route numeric using [EulerProof.formula_ok, EulerProof.all_ok]
#print axioms numeric_verified
