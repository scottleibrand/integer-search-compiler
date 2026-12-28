import Std

/- A warm pass over a fixed schedule. K contains all local inputs, including
   any grouping metadata. V is a complete immutable output table. A step may
   read exactly the predecessors listed in deps, in any order. Slot 0 is the
   newest table in a prefix, slot 1 the preceding one, and so on. -/
namespace Incremental

structure Node (K V : Type) (n : Nat) where
  deps : List (Fin n)
  eval : K → List V → V

inductive Plan (K V : Type) : Nat → Type where
  | empty : Plan K V 0
  | push {n : Nat} (p : Plan K V n) (s : Node K V n) : Plan K V (n+1)

structure Entry (V : Type) where
  value : V
  changed : Bool

variable {K V : Type}

def fresh (a : Nat → K) : {n : Nat} → Plan K V n → Fin n → V
  | _, .empty => Fin.elim0
  | n+1, .push p s =>
    let earlier := fresh a p
    Fin.cases (s.eval (a n) (s.deps.map earlier)) earlier

variable [DecidableEq K] [DecidableEq V]

def record (old new : V) : Entry V := ⟨new, decide (old ≠ new)⟩

/-- Read an existing cache. Rebuild only if local inputs or a predecessor
    changed. Stop propagation when a rebuilt output equals its old value. -/
def update (a b : Nat → K) : {n : Nat} → Plan K V n →
    (Fin n → V) → Fin n → Entry V
  | _, .empty, _ => Fin.elim0
  | n+1, .push p s, cache =>
    let earlier := update a b p (fun i => cache i.succ)
    let next := if a n = b n ∧ (s.deps.all fun i => !(earlier i).changed) = true
                then cache 0
                else s.eval (b n) (s.deps.map fun i => (earlier i).value)
    Fin.cases (record (cache 0) next) earlier

/-- For any valid prior cache, every updated table equals the corresponding
    full solve, and every flag says exactly whether its value changed. -/
theorem correct (a b : Nat → K) {n : Nat} (p : Plan K V n) :
    update a b p (fresh a p) = fun i => record (fresh a p i) (fresh b p i) := by
  induction p with
  | empty => funext i; exact Fin.elim0 i
  | @push n p s ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [fresh, update, Fin.cases_zero, Fin.cases_succ, ih]
      unfold record
      split
      · next h =>
        have same : s.deps.map (fresh a p) = s.deps.map (fresh b p) := by
          apply List.map_congr_left
          intro j hj
          have hj' := List.all_eq_true.mp h.2 j hj
          simpa using hj'
        rw [h.1, same]
      · rfl
    · simp only [fresh, update, Fin.cases_succ, ih]

/-- Repeated edits use the actual outputs of the preceding pass as the next
    cache. The list records the entire cache at each step. -/
def replay {n : Nat} (p : Plan K V n) (a : Nat → K) (cache : Fin n → V) :
    List (Nat → K) → List (Fin n → V)
  | [] => []
  | b :: rest =>
    let next := fun i => (update a b p cache i).value
    next :: replay p b next rest

theorem every_edit {n : Nat} (p : Plan K V n) (a : Nat → K) (edits : List (Nat → K)) :
    replay p a (fresh a p) edits = edits.map (fun b => fresh b p) := by
  induction edits generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [replay, correct, record, List.map_cons, ih]

#print axioms correct
#print axioms every_edit
end Incremental
