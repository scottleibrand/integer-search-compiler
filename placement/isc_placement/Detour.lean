/-! A plan whose moves have no direct order needs at least one move more, whatever
the order and the stops on the way. -/
namespace Placement

def Step.movers : Step → List Nat
  | .put v _ => [v]
  | .swap a b => [a, b]

def Step.single : Step → Bool
  | .put _ _ => true
  | .swap _ _ => false

/-- How many VMs have a host that is not their goal. -/
def far (goal loc : List Nat) : Nat := ((goal.zip loc).filter fun p => p.2 != 0 && p.1 != p.2).length

theorem far_set {goal loc : List Nat} {v g h h0 : Nat} (z : h ≠ 0) (hg : goal[v]? = some g) (hl : loc[v]? = some h0) :
    far goal (loc.set v h) + (if h0 != 0 && g != h0 then 1 else 0) = far goal loc + (if g != h then 1 else 0) := by
  induction goal generalizing loc v with
  | nil => simp at hg
  | cons a goal ih =>
    cases loc with
    | nil => simp at hl
    | cons b loc =>
      cases v with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hg hl
        subst hg hl
        have z : (h != 0) = true := by simpa using z
        simp only [far, List.set_cons_zero, List.zip_cons_cons, List.filter_cons, z, Bool.true_and]
        split <;> split <;> simp <;> omega
      | succ v =>
        have := ih (v := v) (loc := loc) (by simpa using hg) (by simpa using hl)
        simp only [far, List.set_cons_succ, List.zip_cons_cons, List.filter_cons] at this ⊢
        split <;> (try simp only [List.length_cons]) <;> omega

/-- Each VM away from its goal costs a move. With no move beyond those, every step goes straight to a goal. -/
theorem run_least {c : Case} {goal : List Nat} (size : goal.length = c.jobs.length) {ops : List Step} {s e : State}
    (single : ∀ op ∈ ops, op.single = true) (len : s.loc.length = goal.length) (r : run c s ops = some e)
    (ends : e.loc = goal) : s.moves + far goal s.loc ≤ e.moves ∧
      (e.moves = s.moves + far goal s.loc → ops = (ops.flatMap Step.movers).map fun v => .put v (goal[v]?.getD 0)) := by
  induction ops generalizing s with
  | nil =>
    cases r
    have : far goal goal = 0 := by
      unfold far
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p m
      have : p.1 = p.2 := by
        obtain ⟨i, h⟩ := List.mem_iff_getElem?.mp m
        rw [List.getElem?_zip_eq_some] at h
        exact Option.some.inj (h.1.symm.trans h.2)
      simp [this]
    rw [ends, this]
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons op ops ih =>
    obtain ⟨n, st, r⟩ := Option.bind_eq_some_iff.mp (show (step c s op).bind (fun next => run c next ops) = some e from r)
    cases op with
    | swap a b => simpa [Step.single] using single (.swap a b) (by simp)
    | put v h =>
      simp only [step] at st
      split at st
      · rename_i w
        cases st
        have ok := (Bool.and_eq_true_iff.mp w).2
        unfold allowedArrival at ok
        cases hx : c.jobs[v]? with
        | none => simp [hx] at ok
        | some x =>
          have z : h ≠ 0 := by
            simp only [hx, Bool.and_eq_true, okHost, bne_iff_ne] at ok
            exact ok.1.1.1.1.1.1.1
          have lt : v < goal.length := size ▸ (List.getElem?_eq_some_iff.mp hx).1
          obtain ⟨g, hg⟩ : ∃ g, goal[v]? = some g := ⟨_, List.getElem?_eq_getElem lt⟩
          obtain ⟨h0, hl⟩ : ∃ h0, s.loc[v]? = some h0 := ⟨_, List.getElem?_eq_getElem (len ▸ lt)⟩
          have key := far_set (goal := goal) z hg hl
          have loc : (arrive c s v h).loc = s.loc.set v h := by unfold arrive; dsimp only; split <;> rfl
          have moves : (arrive c s v h).moves = s.moves + if h0 != 0 then 1 else 0 := by
            unfold arrive
            simp only [hl, Option.getD_some]
            split <;> rfl
          obtain ⟨le, eq⟩ := ih (s := arrive c s v h) (fun op m => single op (by simp [m])) (by rw [loc, List.length_set, len]) r
          rw [loc, moves] at le eq
          have a : (if h0 != 0 && g != h0 then 1 else 0) ≤ if h0 != 0 then 1 else 0 := by
            cases h0 != 0 <;> cases g != h0 <;> simp
          refine ⟨by omega, fun t => ?_⟩
          have b : (if g != h then 1 else 0) = 0 := by omega
          have b : g = h := by
            by_cases k : g = h
            · exact k
            · simp [k] at b
          have rest := eq (by omega)
          rw [List.flatMap_cons, List.map_append, ← rest]
          simp [Step.movers, hg, b]
      · cases st

theorem longer {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known} {n : Nat} {vs : List Nat} (a : Agrees c q f)
    (j : jam c q n [] vs = true) {ops : List Step} {e : State} (single : ∀ op ∈ ops, op.single = true)
    (r : run (c.plan f ret) (startState (c.plan f ret)) ops = some e) (ends : e.loc = (c.plan f ret).jobs.map VM.dst) :
    (moved (c.plan f ret)).length < e.moves := by
  obtain ⟨le, eq⟩ := run_least (c := c.plan f ret) (by simp) single (by simp [startState]) r ends
  have small : (moved (c.plan f ret)).length ≤ far ((c.plan f ret).jobs.map VM.dst) (startState (c.plan f ret)).loc := by
    unfold moved far startState
    generalize (c.plan f ret).jobs = xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
      have imp : (x.src != 0 && x.dst != 0 && x.src != x.dst) = true → (x.src != 0 && x.dst != x.src) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact fun h => ⟨h.1.1, fun k => h.2 k.symm⟩
      by_cases k : (x.src != 0 && x.dst != 0 && x.src != x.dst) = true
      · rw [ite_eq_left k, ite_eq_left (imp k)]
        exact Nat.succ_le_succ ih
      · rw [ite_eq_right k]
        split
        · exact Nat.le_succ_of_le ih
        · exact ih
  have zero : (startState (c.plan f ret)).moves = 0 := rfl
  refine Nat.lt_of_not_le fun m => ?_
  have straight := eq (by omega)
  rw [straight] at r
  refine jam_run a j (m := fun _ => false) ⟨?_, ?_⟩ (by simp) (by simp) (ops := ops.flatMap Step.movers) (by
    simpa only [List.getElem?_map] using r) ends
  · apply List.ext_getElem?
    intro i
    simp [startState, plan_jobs, List.getElem?_zipIdx, Function.comp_def, put, place]
  · intro F
    simp [startState, sumJobs, zero_sum]

/-- Any sequence of single moves and placements that carries out this assignment makes more
than n moves, detours included. Swaps, which move two VMs at once, are not covered. -/
def Snapshot.Longer (s : Snapshot) (dst ret : List Nat) (n : Nat) : Prop :=
  ∃ c, s.Reads .equal c ∧ ∀ ops e, (∀ op ∈ ops, op.single = true) →
    run (c.follow dst ret none) (startState (c.follow dst ret none)) ops = some e →
    e.loc = (c.follow dst ret none).jobs.map VM.dst → n < e.moves

/-- The VMs vs block each other, given where q says that they and some others end. -/
theorem Snapshot.longer {s : Snapshot} {dst ret : List Nat} {n : Nat} (u : Units) (sample : Case) (q : Known) (vs : List Nat)
    (whole : s.whole u [] = true) (same : sample = s.case u .equal [])
    (h : (decide ((moved (sample.follow dst ret none)).length = n) &&
      q.all (fun p => dst.getD p.1 0 == p.2 && decide (p.1 < sample.jobs.length)) &&
      jam sample q (vs.length+1) [] vs) = true) : s.Longer dst ret n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  refine ⟨_, ⟨u, [], whole, rfl⟩, ?_⟩
  rw [← same]
  intro ops e single r ends
  rw [← h.1.1]
  exact Placement.longer (f := fun v => dst.getD v 0) (fun p m => h.1.2 p m) h.2 single r ends

#print axioms Snapshot.longer
end Placement
