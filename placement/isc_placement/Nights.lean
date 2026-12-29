/-! A plan split into nights that run one step at a time. After each night the
plan either may stop, or has to go on. -/
namespace Placement

/-- `stop` holds a witness that the plan may end after this night. Any number will do when the statement is read. -/
structure Night where
  steps : List Step
  stop : Option Nat

/-- What the nights have to respect. `minutes` has an entry per VM and `windows` one per night.
A host in `arrivals` takes at most that many VMs per night. The weight of a VM without a host counts as missing.
Loads over capacity compare in parts of 1/scale. -/
structure Rules where
  minutes : List Nat
  windows : List Nat
  arrivals : List (Nat × Nat)
  weights : List Nat
  scale : Nat

def Step.vms : Step → List Nat
  | .put v _ => [v]
  | .swap a b => [a, b]

def time (r : Rules) (ops : List Step) : Nat := ((ops.flatMap Step.vms).map fun v => r.minutes.getD v 0).sum

/-- The hosts that VMs arrive at, one entry per arrival. -/
def landed (c : Case) (s : State) : List Step → List Nat
  | [] => []
  | op::ops => (match op with
      | .put _ h => [h]
      | .swap a b => [s.loc[a]?.getD 0, s.loc[b]?.getD 0]) ++
    match step c s op with
    | none => []
    | some n => landed c n ops

/-- Where VMs are, and the load of every limit in order. -/
structure Look where
  loc : List Nat
  loads : List Nat

def look (c : Case) (s : State) : Look := ⟨s.loc, c.limits.map (live c s)⟩

def together (loc : List Nat) (p : Nat × Nat) : Bool := !separatedAt loc p
def crowded (c : Case) (loc : List Nat) (k : Nat) (hs : List Nat) : Nat :=
  ((c.jobs.zip loc).filter fun q => q.1.service == k && hs.contains q.2).length
def meets (loc : List Nat) (row : List (Nat × Nat)) : Bool := row.all fun p => loc[p.1]? == some p.2

/-- Every rule holds, or is broken no further than at the start. Each VM is where it began or on a host it may use. -/
def Safe (c : Case) (a b : Look) : Prop :=
  (∀ q ∈ c.jobs.zip b.loc, q.2 = q.1.src ∨ okHost c q.1 q.2 = true) ∧
  (∀ q ∈ c.limits.zip (a.loads.zip b.loads), q.2.2 ≤ max q.1.cap q.2.1) ∧
  (∀ p ∈ c.apart, together b.loc p = true → together a.loc p = true ∧ b.loc[p.1]? = a.loc[p.1]?) ∧
  (∀ p ∈ c.spreads, ∀ hs ∈ p.domains, crowded c b.loc p.service hs ≤ max p.cap (crowded c a.loc p.service hs)) ∧
  ∀ row ∈ c.forbidden, meets b.loc row = true → meets a.loc row = true

instance (c : Case) (a b : Look) : Decidable (Safe c a b) := by
  unfold Safe
  infer_instance

/-- What is left to do: VMs on a host they may not stay on, hosts still to empty,
exceeded limits, and the weight of VMs without a host. -/
def todo (c : Case) (r : Rules) (a : Look) : List Nat :=
  [((c.jobs.zip a.loc).filter fun q => q.2 != 0 && !(c.online.contains q.2 && q.1.allowed.contains q.2)).length,
   (c.retired.filter fun h => a.loc.contains h).length,
   ((c.limits.zip a.loads).filter fun q => decide (q.1.cap < q.2)).length + (c.apart.filter (together a.loc)).length +
     (c.spreads.map fun p => (p.domains.filter fun hs => decide (p.cap < crowded c a.loc p.service hs)).length).sum +
     (c.forbidden.filter (meets a.loc)).length,
   ((r.weights.zip a.loc).map fun q => if q.2 == 0 then q.1 else 0).sum]

/-- Load over capacity for every online host and resource that counts toward the peak. -/
def heats (c : Case) (r : Rules) (a : Look) : List Nat :=
  ((c.limits.zip a.loads).filter fun q => q.1.selected).map fun q => q.2 * (r.scale / q.1.cap)

def atLeast (xs : List Nat) (t : Nat) : Nat := (xs.filter fun x => decide (t ≤ x)).length

/-- With both lists sorted from the highest value down, b has the lower one at the first
difference. That is, fewer values of b reach some t, and equally many reach any value above it. -/
def Cooler (a b : List Nat) : Prop := ∃ t, atLeast b t < atLeast a t ∧ ∀ u ∈ a ++ b, t < u → atLeast b u = atLeast a u

def lower : List Nat → List Nat → Bool
  | x::xs, y::ys => decide (y < x) || x == y && lower xs ys
  | _, _ => false

/-- b has less left to do than a. The first item that differs decides, and the loads break a tie. -/
def Better (c : Case) (r : Rules) (a b : Look) : Prop :=
  lower (todo c r a) (todo c r b) = true ∨ todo c r a = todo c r b ∧ Cooler (heats c r a) (heats c r b)

/-- From state s, with `last` the latest state in which the plan could stop, the
nights lead to `goal` within their windows. Every night with a stop but the last
one ends in a safe state that beats `last`, or is idle right after a stop. -/
def Nightly (c : Case) (r : Rules) (goal : List Nat) : State → Look → List Nat → List Night → Prop
  | s, _, _, [] => s.loc = goal
  | _, _, [], _::_ => False
  | s, last, w::ws, n::ns => time r n.steps ≤ w ∧
    (∀ p ∈ r.arrivals, ((landed c s n.steps).filter (· == p.1)).length ≤ p.2) ∧
    ∃ e, run c s n.steps = some e ∧
      ((ns ≠ [] ∧ n.stop.isSome = true) → (n.steps = [] ∧ s.loc = last.loc) ∨
        Safe c (look c (startState c)) (look c e) ∧ Better c r last (look c e)) ∧
      Nightly c r goal e (if n.stop.isSome then look c e else last) ws ns

/-! The checker adds up each host's VMs once, then reads all of that host's limits. -/

def rowLive (c : Case) (s : State) (l : Limit) (here : List Nat) : Nat :=
  if l.stay != 0 then live c s l else here[l.dim]?.getD 0 * (l.stay + l.free)

def table (c : Case) (s : State) : List Limit → Nat → List Nat → List Nat
  | [], _, _ => []
  | l::ls, h, here =>
    if l.host == h then rowLive c s l here :: table c s ls h here
    else
      let next := guests c s l.host
      rowLive c s l next :: table c s ls l.host next

theorem rowLive_eq (c : Case) (s : State) (l : Limit) : rowLive c s l (guests c s l.host) = live c s l := by
  have e := rowLoad_eq { c with retired := [] } s l
  simpa [rowLoad, load, rowLive, live, guests] using e

theorem table_eq (c : Case) (s : State) (ls : List Limit) (h : Nat) :
    table c s ls h (guests c s h) = ls.map (live c s) := by
  induction ls generalizing h with
  | nil => rfl
  | cons l ls ih =>
    rw [table, List.map_cons]
    split
    · rename_i k
      have k : l.host = h := by simpa using k
      subst k
      rw [rowLive_eq, ih]
    · show rowLive c s l (guests c s l.host) :: table c s ls l.host (guests c s l.host) = _
      rw [rowLive_eq, ih]

def view (c : Case) (s : State) : Look := ⟨s.loc, table c s c.limits 0 (guests c s 0)⟩

theorem view_eq (c : Case) (s : State) : view c s = look c s := by rw [view, table_eq]; rfl

def cooler (t : Nat) (a b : List Nat) : Bool :=
  decide (atLeast b t < atLeast a t) && (a ++ b).all fun u => !decide (t < u) || atLeast b u == atLeast a u

def better (c : Case) (r : Rules) (t : Nat) (a b : Look) : Bool :=
  let x := todo c r a
  let y := todo c r b
  lower x y || x == y && cooler t (heats c r a) (heats c r b)

theorem better_sound {c : Case} {r : Rules} {t : Nat} {a b : Look} (h : better c r t a b = true) : Better c r a b := by
  simp only [better, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨e, h⟩
  · exact .inl h
  · refine .inr ⟨e, t, ?_⟩
    simp only [cooler, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_iff_eq] at h
    exact ⟨h.1, fun u m k => (h.2 u m).resolve_left (by simp [k])⟩

def nightly (c : Case) (r : Rules) (goal : List Nat) (first : Look) : State → Look → List Nat → List Night → Bool
  | s, _, _, [] => s.loc == goal
  | _, _, [], _::_ => false
  | s, last, w::ws, n::ns => decide (time r n.steps ≤ w) &&
    r.arrivals.all (fun p => decide (((landed c s n.steps).filter (· == p.1)).length ≤ p.2)) &&
    match run c s n.steps, n.stop with
    | none, _ => false
    | some e, none => nightly c r goal first e last ws ns
    | some e, some t =>
      let now := view c e
      (ns.isEmpty || n.steps.isEmpty && s.loc == last.loc || decide (Safe c first now) && better c r t last now) &&
        nightly c r goal first e now ws ns

theorem nightly_sound {c : Case} {r : Rules} {goal : List Nat} {ns : List Night} {s : State} {last : Look}
    {ws : List Nat} (h : nightly c r goal (look c (startState c)) s last ws ns = true) :
    Nightly c r goal s last ws ns := by
  induction ns generalizing s last ws with
  | nil => simpa [nightly, Nightly] using h
  | cons n ns ih =>
    cases ws with
    | nil => simp [nightly] at h
    | cons w ws =>
      rw [nightly, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨⟨a, b⟩, h⟩ := h
      refine ⟨by simpa using a, by simpa using b, ?_⟩
      cases e : run c s n.steps with
      | none => simp [e] at h
      | some x =>
        refine ⟨x, rfl, ?_⟩
        cases k : n.stop with
        | none =>
          simp only [e, k] at h
          exact ⟨by simp, by simpa using ih h⟩
        | some t =>
          simp only [e, k, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, view_eq] at h
          refine ⟨fun m => ?_, by simpa using ih h.2⟩
          rcases h.1 with (z | z) | z
          · exact absurd (List.isEmpty_iff.mp z) m.1
          · exact .inl ⟨List.isEmpty_iff.mp z.1, by simpa using z.2⟩
          · exact .inr ⟨z.1, better_sound z.2⟩

/-- The capacities that count toward the peak divide the scale, so `heats` rounds nothing. -/
def Rules.exact (r : Rules) (c : Case) : Bool :=
  r.scale != 0 && c.limits.all fun l => !l.selected || l.cap == 0 || r.scale % l.cap == 0

/-- The nights carry out the plan under these rules. -/
def Snapshot.Scheduled (s : Snapshot) (r : Rules) (dst ret : List Nat) (nights : List Night) : Prop :=
  ∃ c scale, s.Reads .equal c ∧ { r with scale := scale }.exact (c.follow dst ret none) = true ∧
    Nightly (c.follow dst ret none) { r with scale := scale } ((c.follow dst ret none).jobs.map VM.dst)
      (startState (c.follow dst ret none)) (look (c.follow dst ret none) (startState (c.follow dst ret none))) r.windows nights

theorem Snapshot.scheduled {s : Snapshot} {r : Rules} {dst ret : List Nat} {ns : List Night} (u : Units) (sample : Case)
    (whole : s.whole u [] = true) (same : sample = (s.case u .equal []).follow dst ret none)
    (h : (r.exact sample && nightly sample r (sample.jobs.map VM.dst) (view sample (startState sample)) (startState sample)
      (view sample (startState sample)) r.windows ns) = true) : s.Scheduled r dst ret ns := by
  rw [Bool.and_eq_true, view_eq] at h
  refine ⟨_, r.scale, ⟨u, [], whole, rfl⟩, ?_⟩
  rw [← same]
  exact ⟨h.1, nightly_sound h.2⟩

/-! Every schedule has to spend the time that the moves take. -/

theorem arrive_loc (c : Case) (s : State) (v h : Nat) : (arrive c s v h).loc = s.loc.set v h := by
  unfold arrive
  dsimp only
  split <;> rfl

theorem step_loc {c : Case} {s e : State} {op : Step} (h : step c s op = some e) {v : Nat} (m : v ∉ op.vms) :
    e.loc[v]? = s.loc[v]? := by
  cases op with
  | put w k =>
    simp only [step] at h
    split at h
    · cases h
      rw [arrive_loc, List.getElem?_set_ne (by simp [Step.vms] at m; omega)]
    · cases h
  | swap a b =>
    simp only [step] at h
    split at h
    · cases h
      simp [Step.vms] at m
      rw [arrive_loc, arrive_loc, List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    · cases h

theorem run_loc {c : Case} {ops : List Step} {s e : State} (h : run c s ops = some e) {v : Nat}
    (m : v ∉ ops.flatMap Step.vms) : e.loc[v]? = s.loc[v]? := by
  induction ops generalizing s with
  | nil => cases h; rfl
  | cons op ops ih =>
    rw [List.flatMap_cons, List.mem_append, not_or] at m
    rw [run] at h
    cases k : step c s op with
    | none => simp [k] at h
    | some n =>
      rw [k] at h
      exact (ih h m.2).trans (step_loc k m.1)

theorem nightly_loc {c : Case} {r : Rules} {goal : List Nat} {ns : List Night} {s : State} {last : Look} {ws : List Nat}
    (h : Nightly c r goal s last ws ns) {v : Nat} (m : v ∉ (ns.flatMap Night.steps).flatMap Step.vms) :
    goal[v]? = s.loc[v]? := by
  induction ns generalizing s last ws with
  | nil =>
    have h : s.loc = goal := by simpa [Nightly] using h
    rw [h]
  | cons n ns ih =>
    cases ws with
    | nil => exact h.elim
    | cons w ws =>
      obtain ⟨_, _, e, k, _, h⟩ := h
      rw [List.flatMap_cons, List.flatMap_append, List.mem_append, not_or] at m
      exact (ih h m.2).trans (run_loc k m.1)

theorem nightly_time {c : Case} {r : Rules} {goal : List Nat} {ns : List Night} {s : State} {last : Look} {ws : List Nat}
    (h : Nightly c r goal s last ws ns) : time r (ns.flatMap Night.steps) ≤ (ws.take ns.length).sum := by
  induction ns generalizing s last ws with
  | nil => simp [time]
  | cons n ns ih =>
    cases ws with
    | nil => exact h.elim
    | cons w ws =>
      obtain ⟨a, _, e, _, _, h⟩ := h
      have b := ih h
      simp only [time, List.flatMap_cons, List.flatMap_append, List.map_append, List.sum_append_nat,
        List.length_cons, List.take_succ_cons, List.sum_cons] at a b ⊢
      omega

theorem sum_sub (f : Nat → Nat) {xs ys : List Nat} (d : xs.Nodup) (h : ∀ x ∈ xs, x ∈ ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have p := List.perm_cons_erase (h x (by simp))
    rw [(p.map f).sum_nat, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    rw [List.nodup_cons] at d
    refine Nat.add_le_add_left (ih d.2 fun y m => ?_) _
    exact (List.mem_erase_of_ne (by rintro rfl; exact d.1 m)).mpr (h y (by simp [m]))

/-- The VMs that end somewhere else than they began. -/
def Snapshot.travel (s : Snapshot) (dst : List Nat) : List Nat :=
  (List.range s.vms.length).filter fun v => s.vms[v]?.map Request.src != some (dst.getD v 0)

/-- If the first n windows are too short for the moves together, then every schedule
of this plan takes more than n nights, in any order and with any detours. -/
theorem Snapshot.more_nights {s : Snapshot} {r : Rules} {dst ret : List Nat} (n : Nat)
    (h : (r.windows.take n).sum < ((s.travel dst).map fun v => r.minutes.getD v 0).sum) {ns : List Night}
    (k : s.Scheduled r dst ret ns) : n < ns.length := by
  obtain ⟨_, scale, ⟨u, q, _, rfl⟩, _, k⟩ := k
  have t := nightly_time k
  refine Nat.lt_of_not_le fun m => ?_
  have a : ((s.travel dst).map fun v => r.minutes.getD v 0).sum ≤
      time { r with scale := scale } (ns.flatMap Night.steps) := by
    refine sum_sub _ (List.nodup_range.filter _) fun v m => Decidable.byContradiction fun x => ?_
    have e := nightly_loc k x
    obtain ⟨m, y⟩ := List.mem_filter.mp m
    have m := List.mem_range.mp m
    simp [startState, Case.follow, Snapshot.case, Snapshot.job, m] at e y
    exact y e.symm
  have b : (r.windows.take ns.length).sum ≤ (r.windows.take n).sum := by
    have e : r.windows.take ns.length = (r.windows.take n).take ns.length := by rw [List.take_take, Nat.min_eq_left m]
    rw [e]
    have := congrArg List.sum (List.take_append_drop ns.length (r.windows.take n))
    rw [List.sum_append_nat] at this
    omega
  omega

#print axioms Snapshot.scheduled
#print axioms Snapshot.more_nights
end Placement
