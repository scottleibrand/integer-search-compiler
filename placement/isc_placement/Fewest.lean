/-! Certificates that at least n limits must be raised before any plan exists,
however far each one is raised. A refutation that cites only some limits rules
out every relaxation that leaves those alone. So one of them has to be raised,
and the walk continues below each. -/
namespace Placement

/-- Keep only the limits in ks. The others stay in place as rows that nothing uses. -/
def Case.cite (c : Case) (ks : List Key) : Case :=
  { c with
    limits := c.limits.map fun l => if keyOf l ∈ ks then l else { l with stay := 0, free := 0 }
    maxMoves := if .moves ∈ ks then c.maxMoves else none
    moveCaps := c.moveCaps.filter fun p => decide (.group p.1 ∈ ks) }

structure Cited where
  keys : List Key
  script : List (Item Reason)

/-- Read one proof for every relaxation that raises all of ks and fewer than n more. -/
def climb (c : Case) : Nat → List Key → List Cited → Option (List Cited)
  | 0, _, es => some es
  | _+1, _, [] => none
  | n+1, ks, e :: es =>
    if (e.keys.all fun k => decide (k ∉ ks)) && refuted (c.cite e.keys) e.script then
      e.keys.foldlM (fun es k => climb c n (k :: ks) es) es
    else none

def climbs (c : Case) (n : Nat) (es : List Cited) : Bool :=
  match climb c n [] es with
  | some [] => true
  | _ => false

variable {c : Case} {f : Nat → Nat} {ret : List Nat} {up : Key → Nat} {ks : List Key}

theorem cite_good (g : Good (c.raise up) f ret) (same : ∀ k ∈ ks, up k = 0) : Good (c.cite ks) f ret := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := g
  refine ⟨g1, g2, g3, g4, ?_, g6, ?_, ?_, ?_, g10, g11⟩
  · intro p hp
    have w := g5 p hp
    simp only [poolOK, Case.plan, Case.raise, Case.cite, Bool.and_eq_true, List.all_eq_true, List.mem_map] at w ⊢
    refine ⟨w.1, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    have w := w.2 _ ⟨l, hl, rfl⟩
    split
    · exact w
    · cases ph : l.physical <;> cases sh : p.share <;> simp [qty, initial, zero_sum]
  · intro l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    have w := g7 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
    split
    · rename_i m
      simp only [same _ m, Nat.add_zero] at w
      exact w
    · have zero (d : Case) (s : State) : load d s { r with stay := 0, free := 0 } = 0 := by
        have := left_zero d s (l := { r with stay := 0, free := 0 }) rfl
        simp only [load, live, this]
        simp [qty, zero_sum]
      have none_ (d : Case) : start d { r with stay := 0, free := 0 } = 0 := by
        simp [start, initial, zero_sum]
      simp [Within, over, zero, none_]
  · intro k hk
    simp only [Case.plan, Case.cite] at hk
    split at hk
    · rename_i m
      have := g8 k (by simpa [Case.plan, Case.raise, same _ m] using hk)
      exact this
    · simp at hk
  · intro p hp
    have hp := List.mem_filter.mp hp
    have m : Key.group p.1 ∈ ks := by simpa using hp.2
    have := g9 p (List.mem_map.mpr ⟨p, hp.1, by simp [same _ m]⟩)
    exact this

theorem climb_sound (g : Good (c.raise up) f ret) {raised : List Key} (rest : ∀ k, k ∉ raised → up k = 0)
    {n : Nat} : ∀ {ks : List Key} {es out : List Cited}, climb c n ks es = some out → ks.Nodup →
      (∀ k ∈ ks, k ∈ raised) → ks.length + n ≤ raised.length := by
  induction n with
  | zero => intro ks _ _ _ nd sub; exact List.Nodup.length_le_of_subset nd sub
  | succ n ih =>
    intro ks es out h nd sub
    cases es with
    | nil => simp [climb] at h
    | cons e es =>
      rw [climb] at h
      split at h
      · rename_i ok
        rw [Bool.and_eq_true, List.all_eq_true] at ok
        by_cases w : ∃ k ∈ e.keys, up k ≠ 0
        · obtain ⟨k, hk, w⟩ := w
          obtain ⟨_, _, h⟩ := fold_some h k hk
          have new : k ∉ ks := by simpa using ok.1 k hk
          have := ih h (List.nodup_cons.mpr ⟨new, nd⟩) fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj
            · exact Decidable.byContradiction fun a => w (rest _ a)
            · exact sub j hj
          rw [List.length_cons] at this
          omega
        · refine absurd (cite_good g fun k hk => ?_) (no_plan ok.2 f ret)
          exact Decidable.byContradiction fun a => w ⟨k, hk, a⟩
      · contradiction

/-- No plan exists after raising fewer than n limits, by any amounts. -/
def Snapshot.Fewest (s : Snapshot) (n : Nat) : Prop :=
  ∀ ks : List Key, ks.length < n → ∀ f ret, ¬ s.Works ks (fun _ => True) f ret

theorem Snapshot.fewest {s : Snapshot} {n : Nat} (cv : Cover) (ok : s.covers cv = true)
    (one : cv.views.all (·.other.isNone) = true) (h : ∀ v ∈ cv.views, ∃ es, climbs (v.case s) n es = true) : s.Fewest n := by
  intro ks few f ret w
  obtain ⟨v, hv, ⟨_, u, q, _, up, z, g, _, k⟩, _⟩ := covered ok w
  have none_ : v.other = none := by simpa using List.all_eq_true.mp one v hv
  obtain ⟨es, h⟩ := h v hv
  rw [show v.case s = v.lone s by simp [View.case, none_]] at h
  unfold climbs at h
  split at h
  · rename_i e
    have := climb_sound (k.good g hosts_pos) (fun k a => lift_zero _ _ (z k a)) e (by simp) (by simp)
    simp only [List.length_nil] at this
    omega
  · contradiction

#print axioms Snapshot.fewest
end Placement
