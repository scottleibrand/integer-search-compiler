-- Public wrappers over the submitted solver. Table lengths are an estimate of
-- setup work only. The equality proofs do not depend on any cost assumption.
namespace RankExact

def tiny (m : Nat) (jobs : List (Nat × Nat)) : Bool :=
  decide (m ≤ 9) && decide
    (jobs.foldl (fun acc job => acc + m*job.1+1) 0 ≤ Shift.period m * (m+1))

-- Immutable lazy constants shared by cutoffs, counts and shift intervals.
-- Never retain caller-provided sizes, budgets, rank lists or observations.
private def rows := FixedMemo.make 10 fun m => Shift.pre m (Shift.period m)
private def guides (d : Nat) := FixedMemo.make 10 fun m => Shift.guide m d

-- Bind each specialization once. Applying (guides d).get directly
-- can rebuild the thunk list on every call in compiled Lean.
private def guide40 := guides 40
private def guide200 := guides 200

private def reuse (m : Nat) (jobs : List (Nat × Nat)) : List Nat :=
  if m ≤ 9 then
    let p := Shift.period m
    let value := Shift.speedy (rows.get m) m p
    let a := guide40.get m
    let c := guide200.get m
    jobs.map fun (n,b) => Shift.one m (Shift.guess m a c n b) value n b
  else solve m jobs

private theorem reuse_eq (m : Nat) (jobs : List (Nat × Nat)) :
    reuse m jobs = solve m jobs := by
  unfold reuse
  split
  · rename_i small
    rw [rows.correct, guide40.correct, guide200.correct, solve, ite_eq_left small]
  · rfl

def cutoffs (m : Nat) (jobs : List (Nat × Nat)) : List Nat :=
  if tiny m jobs then jobs.map fun (n,b) => Shift.fallback m n b
  else reuse m jobs

theorem cutoffs_ok (m : Nat) (jobs : List (Nat × Nat)) :
    cutoffs m jobs = target m jobs := by
  unfold cutoffs
  split
  · unfold target
    apply List.map_congr_left
    intro ⟨n,b⟩ _
    refine Shift.one_ok m 0 (fun _ i => (Shift.table m n (m*n+1))[i]?.getD 0) n b ?_
    intro i hi
    rw [Shift.prefixOK _ _ _ _ hi, Option.getD_some, RankTail.count_correct, ← Shift.enumerated]
  · exact (reuse_eq m jobs).trans (correct m jobs)

-- For counts the second coordinate is a score (inclusive), not a budget.
-- Decline long periods before computing an LCM or allocating any table.
def counts (m : Nat) (jobs : List (Nat × Nat)) : Option (List Nat) :=
  if m ≤ 9 then
    let p := Shift.period m
    let value := Shift.speedy (rows.get m) m p
    some (jobs.map fun (n,k) => value n k)
  else none

theorem counts_ok (m : Nat) (jobs : List (Nat × Nat)) (values : List Nat)
    (ok : counts m jobs = some values) :
    values = jobs.map (fun j => raw m j.1 j.2) := by
  unfold counts at ok
  split at ok
  · rw [← Option.some.inj ok, rows.correct]
    apply List.map_congr_left
    intro ⟨n,k⟩ _
    exact Shift.speedy_ok _ _ _
  · contradiction

def intervals := ShiftCI.intervals cutoffs

theorem intervals_ok (x : List Int) (ys : List (List Int)) (d : Nat) :
    intervals x ys d = ys.map (fun y => ShiftCI.brute x y d) :=
  ShiftCI.intervals_ok cutoffs cutoffs_ok x ys d

end RankExact

#print axioms RankExact.counts_ok
#print axioms RankExact.cutoffs_ok
#print axioms RankExact.intervals_ok
