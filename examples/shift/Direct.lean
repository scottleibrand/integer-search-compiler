-- Conventional exact dynamic programming, one full prefix per sample size.
-- The build script supplies RankTail.lean and RankPrefix.lean in the same
-- translation unit. This control is independent of the two submissions.
namespace Plain
def cutoff (m n b : Nat) :=
  let data := table m n (m*n+1)
  ((List.range (m*n+1)).find? fun i => decide (b < data[i]?.getD 0)).getD (m*n+1)

private theorem agree (xs : List Nat) (f g : Nat → Bool) (eq : ∀ i ∈ xs, f i = g i) :
    xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.find?_cons, eq x (by simp), ih (fun i h => eq i (by simp [h]))]

theorem direct_ok (m n b : Nat) : cutoff m n b = trimRank m n b := by
  unfold cutoff trimRank
  dsimp only
  congr 1
  apply agree
  intro i h
  have hi := List.mem_range.mp h
  rw [prefixOK m n _ i hi, Option.getD_some, RankTail.count_correct, enumerated]
end Plain

def solve (m : Nat) (jobs : List (Nat × Nat)) :=
  jobs.map fun j => Plain.cutoff m j.1 j.2

theorem correct (m : Nat) (jobs : List (Nat × Nat)) : solve m jobs = target m jobs := by
  simp [solve, target, Plain.direct_ok]
