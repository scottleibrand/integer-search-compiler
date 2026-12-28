import Std

/- Each component owns its host state, including any retained loads. A move
   consults and updates only that component. Static constraints and the total
   move budget for a fixed assignment are checked separately. -/
namespace Placement.Components

variable {X Y A B : Type}

def run (step : X → A → Option X) (x : X) : List A → Option X
  | [] => some x
  | a :: rest => (step x a).bind fun next => run step next rest

def joint (f : X → A → Option X) (g : Y → B → Option Y) (s : X × Y) : A ⊕ B → Option (X × Y)
  | .inl a => (f s.1 a).map fun x => (x, s.2)
  | .inr b => (g s.2 b).map fun y => (s.1, y)

def admits (step : X → A → Option X) (x x' : X) (moves : List A) : Prop :=
  ∃ order, order.Perm moves ∧ run step x order = some x'

variable (f : X → A → Option X) (g : Y → B → Option Y)

/-- Any interleaving succeeds precisely when both local subsequences succeed. -/
theorem run_joint (x x' : X) (y y' : Y) (moves : List (A ⊕ B)) :
    run (joint f g) (x, y) moves = some (x', y') ↔
      run f x (moves.filterMap Sum.getLeft?) = some x' ∧
      run g y (moves.filterMap Sum.getRight?) = some y' := by
  induction moves generalizing x y with
  | nil => simp [run]
  | cons a rest ih =>
    cases a with
    | inl a => cases h : f x a <;> simp [run, joint, List.filterMap_cons, Sum.getLeft?, Sum.getRight?, h, ih]
    | inr b => cases h : g y b <;> simp [run, joint, List.filterMap_cons, Sum.getLeft?, Sum.getRight?, h, ih]

private theorem regroup (moves : List (A ⊕ B)) :
    ((moves.filterMap Sum.getLeft?).map Sum.inl ++
     (moves.filterMap Sum.getRight?).map Sum.inr).Perm moves := by
  induction moves with
  | nil => exact .nil
  | cons a rest ih =>
    cases a with
    | inl a => exact ih.cons (.inl a)
    | inr b => exact List.perm_middle.trans (ih.cons (.inr b))

private theorem drop_all (xs : List A) :
    xs.filterMap (fun _ => (none : Option B)) = [] := by
  induction xs <;> simp_all

/-- A feasible ordering exists iff each component has one. For the reverse
    direction concatenate the two local orders, preserving every move. -/
theorem independent (x x' : X) (y y' : Y) (moves : List (A ⊕ B)) :
    admits (joint f g) (x, y) (x', y') moves ↔
      admits f x x' (moves.filterMap Sum.getLeft?) ∧
      admits g y y' (moves.filterMap Sum.getRight?) := by
  constructor
  · rintro ⟨order, hp, ok⟩
    obtain ⟨hl, hr⟩ := (run_joint f g x x' y y' order).mp ok
    exact ⟨⟨_, hp.filterMap _, hl⟩, ⟨_, hp.filterMap _, hr⟩⟩
  · rintro ⟨⟨xs, px, hx⟩, ⟨ys, py, hy⟩⟩
    refine ⟨xs.map Sum.inl ++ ys.map Sum.inr, ?_, ?_⟩
    · exact ((px.map _).append (py.map _)).trans (regroup moves)
    · rw [run_joint]
      simp [List.filterMap_map, Function.comp_def, Sum.getLeft?, Sum.getRight?, drop_all, hx, hy]

#print axioms run_joint
#print axioms independent

end Placement.Components
