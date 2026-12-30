
-- The conclusion concerns the actual function, including every branch.
-- Use explicit rules only. Missing side conditions must stop the proof.
macro "compose_route " fn:ident " using " "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    funext
    unfold $fn
    (try split_ifs) <;> first | rfl | simp (disch := omega) only [$rules,*] <;> rfl))
