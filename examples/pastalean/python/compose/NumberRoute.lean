open PastaLean.User.Root
theorem numeric_verified : numeric = loop := by
  compose_route numeric using [EulerProof.formula_ok, EulerProof.all_ok]
#print axioms numeric_verified

-- Two uses of the checked route in sequence.
def twice (n : Int) := numeric (numeric n)
theorem twice_verified : twice = (fun n => loop (loop n)) := by
  compose_route twice using [numeric_verified]
#print axioms twice_verified

-- The arithmetic side condition must not be silently discarded.
def wrong (n : Int) := if n ≥ -2 then formula n else loop n
example : wrong (-2) ≠ loop (-2) := by
  fail_if_success
    have bad : wrong = loop := by
      compose_route wrong using [EulerProof.formula_ok]
  decide
