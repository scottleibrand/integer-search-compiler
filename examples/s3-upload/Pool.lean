import Std

/- A pool before Close. reserve takes a worker permit. borrow materializes
   or reuses one slice. giveBack publishes a slice. release returns the permit.
   Each event names a single linearized change to a counter. -/
structure State where
  reserved : Nat
  busy : Nat
  idle : Nat
  peak : Nat

inductive Event (cap : Nat) : State → State → Prop
  | reserve (s : State) (h : s.reserved < cap) :
      Event cap s {s with reserved := s.reserved + 1}
  | borrow (s : State) (h : s.busy < s.reserved) :
      Event cap s {s with busy := s.busy + 1, idle := s.idle - 1,
                          peak := max s.peak (s.busy + 1)}
  | giveBack (s : State) (h : 0 < s.busy) :
      Event cap s {s with busy := s.busy - 1, idle := s.idle + 1}
  | release (s : State) (h : s.busy < s.reserved) :
      Event cap s {s with reserved := s.reserved - 1}

def Valid (cap : Nat) (s : State) : Prop :=
  s.busy ≤ s.reserved ∧ s.reserved ≤ cap ∧
  s.busy + s.idle = s.peak ∧ s.peak ≤ cap

theorem step {cap : Nat} {s t : State} (h : Valid cap s)
    (e : Event cap s t) : Valid cap t := by
  cases e <;> simp only [Valid] at * <;> omega

inductive Run (cap : Nat) : State → Prop
  | start : Run cap ⟨0,0,0,0⟩
  | next {s t} (r : Run cap s) (e : Event cap s t) : Run cap t

theorem footprint {cap : Nat} {s : State} (r : Run cap s) :
    s.busy + s.idle = s.peak ∧ s.peak ≤ cap := by
  have v : Valid cap s := by
    induction r with
    | start => simp [Valid]
    | next _ e ih => exact step ih e
  exact v.2.2

theorem saving {cap : Nat} {s : State} (r : Run cap s) (under : s.peak < cap)
    {part : Nat} (p : 0 < part) :
    (s.busy+s.idle)*part < cap*part := by
  rw [(footprint r).1]
  exact Nat.mul_lt_mul_of_pos_right under p

#print axioms footprint
#print axioms saving
