-- The application owns the observable result. Algorithms supply the proof.
namespace Reuse
open ShiftCI

def dispatch (select : Nat → List (Nat × Nat) → Bool) : Solver :=
  fun m jobs => if select m jobs then Blue.solve m jobs else Red.solve m jobs

theorem same (m : Nat) (jobs : List (Nat × Nat)) :
    Blue.solve m jobs = Red.solve m jobs :=
  (Blue.correct m jobs).trans (Red.correct m jobs).symm

theorem application (select : Nat → List (Nat × Nat) → Bool)
    (x : List Int) (ys : List (List Int)) (d : Nat) :
    intervals (dispatch select) x ys d = ys.map (fun y => brute x y d) := by
  apply intervals_ok
  intro m jobs
  unfold dispatch
  split
  · exact Blue.correct m jobs
  · exact Red.correct m jobs

-- An arbitrary future implementation may certify only its accepted inputs.
-- This also admits a checker returning none on a bad external proposal.
abbrev Attempt := Nat → List (Nat × Nat) → Option (List Nat)

def guarded (attempt : Attempt) (backup : Solver) : Solver :=
  fun m jobs => match attempt m jobs with
    | some result => result
    | none => backup m jobs

theorem future (attempt : Attempt)
    (accepted : ∀ m jobs result, attempt m jobs = some result → result = target m jobs)
    (select : Nat → List (Nat × Nat) → Bool)
    (x : List Int) (ys : List (List Int)) (d : Nat) :
    intervals (guarded attempt (dispatch select)) x ys d =
      ys.map (fun y => brute x y d) := by
  apply intervals_ok
  intro m jobs
  unfold guarded
  cases h : attempt m jobs with
  | some r => exact accepted m jobs r h
  | none => simp [dispatch, same, Red.correct]

-- Negative control. Even a proved solver is wrong for a shifted budget.
example : target 2 [(3, 0)] ≠ target 2 [(3, 1)] := by
  simp [target, trimRank, raw, picks, base, List.range_succ, includeFirst, skipFirst]

#print axioms future
#print axioms same
#print axioms application
end Reuse
