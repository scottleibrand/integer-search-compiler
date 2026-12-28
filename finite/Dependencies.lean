import finite.Elimination

namespace Dependencies
open Elimination

/- The physical schedule indexes messages by eliminated axis. The last
   scalar join has index n. It has no conditioning coordinates. -/
def axes (s : Op) := s.1 :: s.2.1

def accepts (seen : List Nat) : List Op → Bool
  | [] => true
  | s :: rest =>
    !(seen.contains s.1) &&
    (s.2.2.all fun arg =>
      (arg.1 < 8192 || seen.contains (arg.1 - 8192)) &&
      arg.2.all (fun i => (axes s).contains i)) &&
    accepts (s.1 :: seen) rest

variable {A V : Type}
abbrev Store (V : Type) := Nat → V
abbrev Step (A V : Type) := Op → List A → List V → V

def input (src cache : Store V) (a : Slot) :=
  if a.1 < 8192 then src a.1 else cache (a.1 - 8192)

def value (step : Step A V) (layout : Store A) (src cache : Store V) (s : Op) :=
  step s ((axes s).map layout) (s.2.2.map (input src cache))

def write (m : Store V) (i : Nat) (v : V) := fun k => if k = i then v else m k

def full (step : Step A V) (layout : Store A) (src : Store V) :
    List Op → Store V → Store V
  | [], cache => cache
  | s :: rest, cache =>
    full step layout src rest (write cache s.1 (value step layout src cache s))

theorem cold (step : Step A V) (layout : Store A) (src : Store V)
    (ss : List Op) (seen : List Nat) (ok : accepts seen ss = true)
    (m n : Store V) (h : ∀ i ∈ seen, m i = n i) :
    ∀ i ∈ ss.map Prod.fst ++ seen, full step layout src ss m i = full step layout src ss n i := by
  induction ss generalizing seen m n with
  | nil => exact h
  | cons s rest ih =>
    simp only [accepts,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,List.contains_iff_mem] at ok
    have same : value step layout src m s = value step layout src n s := by
      unfold value
      congr 1
      apply List.map_congr_left
      intro a ha
      rcases (ok.1.2 a ha).1 with direct | earlier
      · simp [input,direct]
      · simp only [input,h _ earlier]
    intro i hi
    rw [full,full,same]
    apply ih (s.1 :: seen) ok.2
    · intro k hk
      by_cases eq : k = s.1
      · simp [write,eq]
      · simp [write,eq,h k ((List.mem_cons.mp hk).resolve_left eq)]
    · simp only [List.map_cons,List.mem_append,List.mem_cons] at *
      exact or_left_comm.mp (or_assoc.mp hi)

theorem retain (step : Step A V) (l : Store A) (src : Store V) (ss : List Op)
    (seen : List Nat) (ok : accepts seen ss = true) (m : Store V) :
    ∀ i ∈ seen, full step l src ss m i = m i := by
  induction ss generalizing seen m with
  | nil => intros; rfl
  | cons s rest ih =>
    simp only [accepts,Bool.and_eq_true] at ok
    intro i hi
    rw [full,ih (s.1 :: seen) ok.2 _ _ (by simp [hi])]
    have ne : i ≠ s.1 := by intro eq; subst i; simp [hi] at ok
    simp [write,ne]

theorem valid (step : Step A V) (l : Store A) (src : Store V) (ss : List Op)
    (seen : List Nat) (ok : accepts seen ss = true) (m : Store V) :
    ∀ s ∈ ss, full step l src ss m s.1 = value step l src (full step l src ss m) s := by
  induction ss generalizing seen m with
  | nil => simp
  | cons s rest ih =>
    simp only [accepts,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,List.contains_iff_mem] at ok
    intro u hu
    rw [full]
    rcases List.mem_cons.mp hu with eq | later
    · subst u
      rw [retain step l src rest _ ok.2 _ _ (by simp)]
      simp only [write,ite_true]
      unfold value
      congr 1
      apply List.map_congr_left
      intro a ha
      rcases (ok.1.2 a ha).1 with direct | earlier
      · simp [input,direct]
      · have ne : a.1-8192 ≠ s.1 := by
          intro eq
          have := ok.1.1
          rw [eq] at earlier
          simp [earlier] at this
        simp only [input, retain step l src rest _ ok.2 _ _ (List.mem_cons_of_mem _ earlier),
                   write,ite_eq_right ne]
    · exact ih _ ok.2 _ _ later

variable [DecidableEq A] [DecidableEq V]

/- Compare original tables, all participating class layouts and incoming
   messages. A cold solve, changed mode or invalid prior cache uses full. -/
def clean (s : Op) (before after : Store A) (old new prev now : Store V) :=
  (axes s).all (fun i => decide (before i = after i)) &&
  s.2.2.all (fun a => decide (input old prev a = input new now a))

def warm (step : Step A V) (before after : Store A) (old new prev : Store V) :
    List Op → Store V → Store V
  | [], cache => cache
  | s :: rest, cache =>
    let v := if clean s before after old new prev cache then prev s.1
             else value step after new cache s
    warm step before after old new prev rest (write cache s.1 v)

theorem correct (step : Step A V) (before after : Store A) (old new prev : Store V)
    (ss : List Op) (ok : accepts [] ss = true)
    (consistent : ∀ s ∈ ss, prev s.1 = value step before old prev s)
    (initial : Store V) :
    ∀ i ∈ ss.map Prod.fst, warm step before after old new prev ss prev i =
      full step after new ss initial i := by
  have same (cache : Store V) : warm step before after old new prev ss cache =
      full step after new ss cache := by
    clear ok
    induction ss generalizing cache with
    | nil => rfl
    | cons s rest ih =>
      rw [warm,full,ih (fun j hj => consistent j (by simp [hj]))]
      split
      · next skip =>
        simp only [clean,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at skip
        rw [consistent s (by simp)]
        unfold value
        rw [List.map_congr_left skip.1,List.map_congr_left skip.2]
      · rfl
  rw [same]
  exact fun i hi => cold step after new ss [] ok prev initial (by simp) i (List.mem_append_left _ hi)

#print axioms valid
#print axioms cold
#print axioms correct
end Dependencies
