/-! Certificates that no final assignment scores better. A `Goal` adds bounds on
the weight left unplaced, the move cost and the peak, and may ask for a direct
order of moves. `best` turns one refuted goal per objective into a
lexicographic optimum over every plan. -/
namespace Placement

structure Goal where
  weights : List Nat
  missed : Option Nat
  cost : Option Nat
  peak : Option (Nat × Nat)
  ordered : Bool

/-- Some order takes every VM straight to its destination and fits at each step.
No VM can move twice, since `step` refuses a VM that is already there. -/
def Direct (c : Case) : Prop :=
  ∃ (vs : List Nat) (s : State), run c (startState c) (vs.map fun v => .put v ((c.jobs[v]?.map VM.dst).getD 0)) = some s ∧
    s.loc = c.jobs.map VM.dst

/-- Weight of the optional VMs that f leaves out. -/
def lost (c : Case) (w : List Nat) (f : Nat → Nat) : Nat :=
  sumJobs c fun x i => if x.optional && f i == 0 then w[i]?.getD 0 else 0

/-- The peak is some n/d below p. -/
def Below (c : Case) (f : Nat → Nat) (ret : List Nat) (p : Nat × Nat) : Prop :=
  ∃ n d, 0 < d ∧ n * p.2 < p.1 * d ∧ ∀ l ∈ c.limits,
    measured (c.plan f ret) (direct (c.plan f ret)) l = true →
      load (c.plan f ret) (direct (c.plan f ret)) l * d ≤ l.cap * n

def Meets (c : Case) (g : Goal) (f : Nat → Nat) (ret : List Nat) : Prop :=
  (∀ u, g.missed = some u → lost c g.weights f ≤ u) ∧
  (∀ k, g.cost = some k → ((moved (c.plan f ret)).map VM.cost).sum ≤ k) ∧
  (∀ p, g.peak = some p → Below c f ret p) ∧
  (g.ordered = true → Direct (c.plan f ret))

/-- No choice of destinations and retired hosts fits and meets the goal. -/
def Unmet (c : Case) (g : Goal) : Prop :=
  ∀ f ret, Good c f ret → ¬ Meets c g f ret

/-- The host surely counts toward the peak. -/
def sure (c : Case) (q : Known) (l : Limit) : Bool :=
  l.selected && (!c.changedOnly || c.jobs.zipIdx.any fun p =>
    (p.1.src == l.host && p.1.before != p.1.quantities) ||
    q.any fun a => a.1 == p.2 && p.1.src != a.2 && (p.1.src == l.host || a.2 == l.host))

/-- The most a limit permits in a plan that meets the goal. -/
def roof (c : Case) (g : Goal) (q : Known) (l : Limit) : Nat :=
  match g.peak with
  | none => most c l
  | some p => if sure c q l && p.2 != 0 then
      min (most c l) (if l.cap = 0 then 0 else (l.cap * p.1 - 1) / p.2) else most c l

/-- Nonnegative multipliers. rows pairs a limit's index with its price, and t is
the threshold for choosing the cheapest hosts to retire. -/
structure Price where
  missed : Nat
  cost : Nat
  move : Nat
  groups : List Nat
  pools : List Nat
  rows : List (Nat × Nat)
  t : Nat
  big : Nat

inductive Ending where
  | base (r : Reason)
  | roof (k : Nat)
  | full (ks : List Nat)
  | price (p : Price)
  | jam (vs : List Nat)

def priced (c : Case) (p : Price) : List (Limit × Nat) :=
  p.rows.filterMap fun r => c.limits[r.1]?.map fun l => (l, r.2)

/-- Price of a migration by a member of each limited group. -/
def toll (c : Case) (p : Price) (x : VM) : Nat :=
  ((c.moveCaps.zip p.groups).map fun z => if x.group = z.1.1 then z.2 else 0).sum

def pay (c : Case) (g : Goal) (p : Price) (rs : List (Limit × Nat)) (x : VM) (i h : Nat) : Nat :=
  if h = 0 then
    (if x.optional then p.missed * g.weights[i]?.getD 0 else 0) +
      ((c.pools.zip p.pools).map fun z => if x.pool = z.1.id then z.2 else 0).sum
  else (if x.src ≠ 0 ∧ x.src ≠ h then p.cost * x.cost + p.move + toll c p x else 0) +
    (rs.map fun r => r.2 * adds x r.1 h).sum

def choices (c : Case) (q : Known) (x : VM) (i : Nat) : List Nat :=
  match q.find? fun a => a.1 == i with
  | some a => [a.2]
  | none => options c x

def lowest (big : Nat) (xs : List Nat) : Nat := xs.foldr min big

def floor (c : Case) (g : Goal) (q : Known) (p : Price) (rs : List (Limit × Nat)) (x : VM) (i : Nat) : Nat :=
  lowest p.big ((choices c q x i).map (pay c g p rs x i))

/-- The extra a resident pays if its host retires. -/
def push (c : Case) (g : Goal) (q : Known) (p : Price) (rs : List (Limit × Nat)) (x : VM) (i : Nat) : Nat :=
  lowest p.big (((choices c q x i).filter (· != x.src)).map (pay c g p rs x i)) - floor c g q p rs x i

def spare (c : Case) (g : Goal) (q : Known) (l : Limit) : Nat :=
  roof c g q l - base c l

/-- What retiring h is worth. -/
def shut (c : Case) (g : Goal) (q : Known) (p : Price) (rs : List (Limit × Nat)) (h : Nat) : Nat :=
  (sumJobs c fun x i => if x.src = h then push c g q p rs x i else 0) +
    (rs.map fun r => if r.1.host = h then r.2 * spare c g q r.1 else 0).sum

def here (x : VM) (l : Limit) : Nat := held x l * l.free

/-- Whether v cannot arrive at h while vs, and the VMs that q keeps on h, are
where they started and the VMs in there have arrived. Others only add load. -/
def blocked (c : Case) (q : Known) (there vs : List Nat) (v h : Nat) (x : VM) : Bool :=
  let rests := fun (y : VM) (u : Nat) => y.src == h && (vs.contains u || (q.contains (u,h) && !there.contains u))
  let came := fun (u : Nat) => there.contains u && q.contains (u,h)
  c.limits.any (fun l => l.host == h && qty x l != 0 && (over c l ||
    decide (l.cap < qty x l + (base c l + sumJobs c fun y u =>
      (if rests y u && u != v then here y l else 0) + if came u && u != v then adds y l h else 0)))) ||
  c.apart.any (fun p => (p.1 == v || p.2 == v) && p.1 != p.2 &&
    let u := if p.1 == v then p.2 else p.1
    came u || (c.jobs[u]?.any fun y => rests y u))

/-- Whoever of vs moves first is blocked, or leaves the rest jammed. -/
def jam (c : Case) (q : Known) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | n+1, there, vs => !vs.isEmpty && vs.all fun v => q.any fun a => a.1 == v && a.2 != 0 &&
      match c.jobs[v]? with
      | none => false
      | some x => x.src != a.2 && (blocked c q there vs v a.2 x || jam c q n (v::there) (vs.filter (· != v)))

def ending (c : Case) (g : Goal) (q : Known) : Ending → Bool
  | .base r => reason c q r
  | .roof k => match c.limits[k]? with
    | none => false
    | some l => l.host != 0 && (l.stay == 0 || used q l.host) && decide (roof c g q l < least c q l)
  | .full ks =>
    let ls := ks.filterMap fun k => c.limits[k]?
    decide (ls.map Limit.host).Nodup && decide (c.remove < ls.length) &&
    ls.all fun l => l.host != 0 && decide (roof c g q l < base c l)
  | .price p =>
    let rs := priced c p
    c.online.all (· != 0) && (g.missed.isSome || p.missed == 0) && (g.cost.isSome || p.cost == 0) &&
    (c.maxMoves.isSome || p.move == 0) &&
    rs.all (fun r => r.1.host != 0) &&
    decide (p.missed * g.missed.getD 0 + p.cost * g.cost.getD 0 + p.move * c.maxMoves.getD 0 +
      ((c.moveCaps.zip p.groups).map fun z => z.2 * z.1.2).sum +
      ((c.pools.zip p.pools).map fun z => z.2 * z.1.remove).sum +
      (rs.map fun r => r.2 * spare c g q r.1).sum +
      (if p.t = 0 then 0 else
        ((c.online.filter fun h => !used q h).map fun h => p.t - shut c g q p rs h).sum) <
      (sumJobs c fun x i => floor c g q p rs x i) + c.remove * p.t)
  | .jam vs => g.ordered && jam c q (vs.length+1) [] vs

def unmet (c : Case) (g : Goal) (script : List (Item Ending)) : Bool := closes c (ending c g) script

section
variable {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known} {g : Goal}

/-- A value charged at one place is charged at most once. -/
theorem sum_point {hs : List Nat} (nd : hs.Nodup) (a d : Nat) :
    (hs.map fun h => if a = h then d else 0).sum ≤ if a ∈ hs then d else 0 := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    have nd := List.nodup_cons.mp nd
    have ih := ih nd.2
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    by_cases e : a = h
    · subst e
      simp only [nd.1, ite_false] at ih
      simp only [true_or, ite_true]
      omega
    · simp only [e, false_or, ite_false]
      omega

theorem sure_measured (a : Agrees c q f) {l : Limit} (s : sure c q l = true) :
    measured (c.plan f ret) (direct (c.plan f ret)) l = true := by
  simp only [sure, Bool.and_eq_true, Bool.or_eq_true] at s
  simp only [measured, Bool.and_eq_true, Bool.or_eq_true]
  refine ⟨s.1, Or.inl ?_⟩
  rcases s.2 with n | t
  · exact Or.inl n
  · right
    obtain ⟨⟨x, i⟩, m, t⟩ := List.any_eq_true.mp t
    have h := List.mem_zipIdx_iff_getElem?.mp m
    refine List.any_eq_true.mpr ⟨put f x i, List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, h]⟩, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true] at t
    rcases t with t | t
    · simp only [put, t.1, t.2, Bool.true_or, Bool.or_true, Bool.and_true]
    · obtain ⟨b, hb, t⟩ := List.any_eq_true.mp t
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at t
      have v := (a b hb).1
      rw [t.1.1] at v
      simp only [put, v, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      exact ⟨t.2, Or.inl t.1.2⟩

theorem roof_ok (k : Good c f ret) (a : Agrees c q f) (m : Meets c g f ret) {l : Limit} (hl : l ∈ c.limits) :
    load (c.plan f ret) (direct (c.plan f ret)) l ≤ roof c g q l := by
  have w := within k hl
  unfold roof
  split
  · exact w
  · rename_i p hp
    split
    · rename_i s
      simp only [Bool.and_eq_true, bne_iff_ne] at s
      refine Nat.le_min.mpr ⟨w, ?_⟩
      obtain ⟨n, d, dp, lt, all⟩ := m.2.2.1 p hp
      have b := all l hl (sure_measured a s.1)
      generalize load (c.plan f ret) (direct (c.plan f ret)) l = x at b
      split
      · rename_i z
        rw [z, Nat.zero_mul] at b
        exact Nat.le_of_eq ((Nat.mul_eq_zero.mp (Nat.le_zero.mp b)).resolve_right (by omega))
      · rename_i z
        rw [Nat.le_div_iff_mul_le (by omega)]
        have : x * p.2 * d < l.cap * p.1 * d := calc
          x * p.2 * d = x * d * p.2 := Nat.mul_right_comm _ _ _
          _ ≤ l.cap * n * p.2 := Nat.mul_le_mul_right _ b
          _ = l.cap * (n * p.2) := Nat.mul_assoc _ _ _
          _ < l.cap * (p.1 * d) := Nat.mul_lt_mul_of_pos_left lt (by omega)
          _ = l.cap * p.1 * d := (Nat.mul_assoc _ _ _).symm
        have := Nat.lt_of_mul_lt_mul_right this
        omega
    · exact w

theorem roof_sound (k : Good c f ret) (a : Agrees c q f) (m : Meets c g f ret) (i : Nat) :
    ending c g q (.roof i) = false := by
  cases e : ending c g q (.roof i) with
  | false => rfl
  | true =>
    exfalso
    simp only [ending] at e
    split at e
    · contradiction
    · rename_i l hl
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at e
      have lo := least_le k a l e.1.1 (by simpa using e.1.2)
      have hi := roof_ok k a m (List.mem_of_getElem? hl)
      omega

/-- Hosts whose retained load alone is too much must all retire. -/
theorem full_sound (k : Good c f ret) (a : Agrees c q f) (m : Meets c g f ret) (ks : List Nat) :
    ending c g q (.full ks) = false := by
  cases e : ending c g q (.full ks) with
  | false => rfl
  | true =>
    exfalso
    simp only [ending, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨nd, more⟩, bad⟩ := e
    have sub : ∀ h ∈ (ks.filterMap fun i => c.limits[i]?).map Limit.host, h ∈ ret := by
      intro h y
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp y
      have b := List.all_eq_true.mp bad l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at b
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hl
      refine Decidable.byContradiction fun n => ?_
      have w := roof_ok k a m (List.mem_of_getElem? hi)
      rw [load_plan l b.1 (.inr n)] at w
      omega
    have := List.Nodup.length_le_of_subset nd sub
    have r2 : ret.length = c.remove := k.2.1
    rw [List.length_map] at this
    omega

theorem lowest_le {big x : Nat} {xs : List Nat} (h : x ∈ xs) : lowest big xs ≤ x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [lowest, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih h)

theorem choice_ok (k : Good c f ret) (a : Agrees c q f) {x : VM} {i : Nat} (h : c.jobs[i]? = some x) :
    f i ∈ choices c q x i := by
  unfold choices
  split
  · rename_i b e
    have v := (a b (List.mem_of_find?_eq_some e)).1
    have : b.1 = i := by simpa using List.find?_some e
    simp [← this, v]
  · exact option_ok k h

/-- A priced row holds at most its spare room, and nothing once its host retires. -/
theorem row_room (k : Good c f ret) (a : Agrees c q f) (m : Meets c g f ret) {l : Limit} (hl : l ∈ c.limits)
    (z : l.host ≠ 0) :
    (sumJobs c fun x i => adds x l (f i)) ≤ if l.host ∈ ret then 0 else spare c g q l := by
  split
  · rename_i r
    refine Nat.le_trans (sumJobs_le (h := fun _ _ => 0) fun x i h => ?_) (Nat.le_of_eq (sum_zero _))
    unfold adds
    split
    · rename_i e
      exact absurd (e ▸ r) (placed k h (e ▸ z)).2.2
    · omega
  · rename_i r
    have top := roof_ok k a m hl
    rw [load_plan l z (.inr r)] at top
    unfold spare
    omega

theorem pool_gone (k : Good c f ret) {p : Pool} (hp : p ∈ c.pools) :
    (sumJobs c fun x i => if x.pool = p.id ∧ f i = 0 then 1 else 0) ≤ p.remove := by
  have w := k.2.2.2.2.1 p hp
  simp only [poolOK, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at w
  have total := w.1.2
  rw [List.filter_filter, length_filter_sum, length_filter_sum, sum_plan, sum_plan] at total
  have : (sumJobs c fun x i => if x.pool = p.id ∧ f i = 0 then 1 else 0) +
      (sumJobs c fun x i => if ((put f x i).dst != 0 && (put f x i).pool == p.id) then 1 else 0) ≤
      sumJobs c fun x i => if (put f x i).pool == p.id then 1 else 0 := by
    rw [← sumJobs_add]
    refine sumJobs_le fun x i _ => ?_
    by_cases u : x.pool = p.id <;> by_cases v : f i = 0 <;> simp [put, u, v]
  omega

/-- Choosing any `remove` hosts costs at least the threshold bound. -/
theorem threshold (k : Good c f ret) (a : Agrees c q f) (pos : c.online.all (· != 0) = true) (w : Nat → Nat) (t : Nat) :
    c.remove * t ≤ (ret.map w).sum +
      if t = 0 then 0 else ((c.online.filter fun h => !used q h).map fun h => t - w h).sum := by
  split
  · rename_i z
    simp [z]
  · have r1 : ret.Nodup := k.1
    have r2 : ret.length = c.remove := k.2.1
    have r3 : ∀ h ∈ ret, h ∈ c.online := k.2.2.1
    have short : (ret.map fun h => t - w h).sum ≤
        ((c.online.filter fun h => !used q h).map fun h => t - w h).sum := by
      refine sum_subset _ r1 fun h hh => ?_
      rw [List.mem_filter]
      refine ⟨r3 h hh, ?_⟩
      cases u : used q h with
      | false => rfl
      | true =>
        have z : h ≠ 0 := by simpa using List.all_eq_true.mp pos h (r3 h hh)
        exact absurd hh (used_open k a u z).2
    have fill : ret.length * t ≤ (ret.map w).sum + (ret.map fun h => t - w h).sum := by
      clear r1 r2 r3 short k
      induction ret with
      | nil => simp
      | cons y ys ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        omega
    rw [r2] at fill
    omega

theorem pay_split (p : Price) (rs : List (Limit × Nat)) (x : VM) (i : Nat) :
    pay c g p rs x i (f i) ≤
      p.missed * (if x.optional && f i == 0 then g.weights[i]?.getD 0 else 0) +
      (p.cost * (if x.src != 0 && f i != 0 && x.src != f i then x.cost else 0) +
      (p.move * (if x.src != 0 && f i != 0 && x.src != f i then 1 else 0) +
      (((c.moveCaps.zip p.groups).map fun z =>
        z.2 * if x.src ≠ 0 ∧ f i ≠ 0 ∧ x.src ≠ f i ∧ x.group = z.1.1 then 1 else 0).sum +
      (((c.pools.zip p.pools).map fun z => z.2 * if x.pool = z.1.id ∧ f i = 0 then 1 else 0).sum +
      (rs.map fun r => r.2 * adds x r.1 (f i)).sum)))) := by
  unfold pay
  by_cases z : f i = 0
  · have : ((c.pools.zip p.pools).map fun z => if x.pool = z.1.id then z.2 else 0) =
        (c.pools.zip p.pools).map fun z => z.2 * if x.pool = z.1.id ∧ f i = 0 then 1 else 0 := by
      apply List.map_congr_left
      intro y _
      by_cases e : x.pool = y.1.id <;> simp [e, z]
    rw [ite_eq_left z, this]
    cases o : x.optional <;> simp only [z] <;> simp <;> omega
  · rw [ite_eq_right z]
    by_cases s : x.src = 0 <;> by_cases d : x.src = f i
    · simp [z, s] <;> omega
    · simp [z, s] <;> omega
    · simp [z, d] <;> omega
    · have : toll c p x = ((c.moveCaps.zip p.groups).map fun z =>
          z.2 * if x.src ≠ 0 ∧ f i ≠ 0 ∧ x.src ≠ f i ∧ x.group = z.1.1 then 1 else 0).sum := by
        unfold toll
        congr 1
        apply List.map_congr_left
        intro y _
        by_cases e : x.group = y.1.1 <;> simp [e, z, s, d]
      rw [← this]
      simp [z, s, d] <;> omega

theorem price_sound (k : Good c f ret) (a : Agrees c q f) (m : Meets c g f ret) (p : Price) :
    ending c g q (.price p) = false := by
  cases e : ending c g q (.price p) with
  | false => rfl
  | true =>
    exfalso
    simp only [ending, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨⟨pos, e1⟩, e2⟩, e3⟩, ok⟩, e⟩ := e
    have mem : ∀ r ∈ priced c p, r.1 ∈ c.limits := by
      intro r hr
      obtain ⟨y, _, h⟩ := List.mem_filterMap.mp hr
      obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
      exact List.mem_of_getElem? hl
    generalize priced c p = rs at ok e mem
    have r1 : ret.Nodup := k.1
    have r3 : ∀ h ∈ ret, h ∈ c.online := k.2.2.1
    -- Every VM pays at least its floor, plus its push if its host retires.
    have low : (sumJobs c fun x i => floor c g q p rs x i) +
        (ret.map fun h => sumJobs c fun x i => if x.src = h then push c g q p rs x i else 0).sum ≤
        sumJobs c fun x i => pay c g p rs x i (f i) := by
      have sw := sum_swap ret c.jobs.zipIdx (fun h y => if y.1.src = h then push c g q p rs y.1 y.2 else 0)
      have sw : (ret.map fun h => sumJobs c fun x i => if x.src = h then push c g q p rs x i else 0).sum =
          sumJobs c fun x i => (ret.map fun h => if x.src = h then push c g q p rs x i else 0).sum := sw
      rw [sw, ← sumJobs_add]
      refine sumJobs_le fun x i h => ?_
      have one := sum_point r1 x.src (push c g q p rs x i)
      have base : floor c g q p rs x i ≤ pay c g p rs x i (f i) :=
        lowest_le (List.mem_map_of_mem (choice_ok k a h))
      by_cases s : x.src ∈ ret
      · have n : f i ≠ x.src := by
          intro v
          have z : x.src ≠ 0 := by simpa using List.all_eq_true.mp pos _ (r3 _ s)
          exact (placed k h (v ▸ z)).2.2 (v ▸ s)
        have next : lowest p.big (((choices c q x i).filter (· != x.src)).map (pay c g p rs x i)) ≤
            pay c g p rs x i (f i) :=
          lowest_le (List.mem_map_of_mem (List.mem_filter.mpr ⟨choice_ok k a h, by simpa using n⟩))
        rw [ite_eq_left s] at one
        unfold push at one ⊢
        omega
      · rw [ite_eq_right s] at one
        omega
    -- Weigh every constraint by its price.
    have high := sumJobs_le (c := c) fun x i _ => pay_split (c := c) (f := f) (g := g) p rs x i
    rw [sumJobs_add, sumJobs_add, sumJobs_add, sumJobs_add, sumJobs_add] at high
    have s1 : (sumJobs c fun x i => p.missed * (if x.optional && f i == 0 then g.weights[i]?.getD 0 else 0)) ≤
        p.missed * g.missed.getD 0 := by
      unfold sumJobs
      rw [sum_mul]
      cases h : g.missed with
      | none => rw [h] at e1; rw [show p.missed = 0 by simpa using e1]; simp
      | some u => exact Nat.mul_le_mul_left _ (m.1 u h)
    have s2 : (sumJobs c fun x i => p.cost * (if x.src != 0 && f i != 0 && x.src != f i then x.cost else 0)) ≤
        p.cost * g.cost.getD 0 := by
      unfold sumJobs
      rw [sum_mul]
      cases h : g.cost with
      | none => rw [h] at e2; rw [show p.cost = 0 by simpa using e2]; simp
      | some u =>
        have w := m.2.1 u h
        have : ((moved (c.plan f ret)).map VM.cost).sum =
            sumJobs c fun x i => if x.src != 0 && f i != 0 && x.src != f i then x.cost else 0 := by
          rw [moved, sum_filter, sum_plan]
          rfl
        rw [this] at w
        exact Nat.mul_le_mul_left _ w
    have s3 : (sumJobs c fun x i => p.move * (if x.src != 0 && f i != 0 && x.src != f i then 1 else 0)) ≤
        p.move * c.maxMoves.getD 0 := by
      unfold sumJobs
      rw [sum_mul]
      cases h : c.maxMoves with
      | none => rw [h] at e3; rw [show p.move = 0 by simpa using e3]; simp
      | some u =>
        have w := (k.2.2.2.2.2.2.2.1 u (by simp [Case.plan, h])).1
        rw [moved, length_filter_sum, sum_plan] at w
        exact Nat.mul_le_mul_left _ w
    have s6 : (sumJobs c fun x i => ((c.moveCaps.zip p.groups).map fun z =>
        z.2 * if x.src ≠ 0 ∧ f i ≠ 0 ∧ x.src ≠ f i ∧ x.group = z.1.1 then 1 else 0).sum) ≤
        ((c.moveCaps.zip p.groups).map fun z => z.2 * z.1.2).sum := by
      unfold sumJobs
      rw [← sum_swap (c.moveCaps.zip p.groups) c.jobs.zipIdx (fun z y =>
        z.2 * if y.1.src ≠ 0 ∧ f y.2 ≠ 0 ∧ y.1.src ≠ f y.2 ∧ y.1.group = z.1.1 then 1 else 0)]
      refine sum_map_le fun z hz => ?_
      rw [sum_mul]
      have w := (k.2.2.2.2.2.2.2.2.1 z.1 (List.of_mem_zip hz).1).1
      rw [moved, List.filter_filter, length_filter_sum, sum_plan] at w
      refine Nat.mul_le_mul_left _ (Nat.le_trans (sumJobs_le (g := fun x i =>
        if x.src ≠ 0 ∧ f i ≠ 0 ∧ x.src ≠ f i ∧ x.group = z.1.1 then 1 else 0) fun x i _ => ?_) w)
      split
      · rename_i t
        simp [put, t.1, t.2.1, t.2.2.1, t.2.2.2]
      · omega
    have s4 : (sumJobs c fun x i => ((c.pools.zip p.pools).map fun z =>
        z.2 * if x.pool = z.1.id ∧ f i = 0 then 1 else 0).sum) ≤
        ((c.pools.zip p.pools).map fun z => z.2 * z.1.remove).sum := by
      unfold sumJobs
      rw [← sum_swap (c.pools.zip p.pools) c.jobs.zipIdx (fun z y => z.2 * if y.1.pool = z.1.id ∧ f y.2 = 0 then 1 else 0)]
      refine sum_map_le fun z hz => ?_
      rw [sum_mul]
      exact Nat.mul_le_mul_left _ (pool_gone k (List.of_mem_zip hz).1)
    have s5 : (sumJobs c fun x i => (rs.map fun r => r.2 * adds x r.1 (f i)).sum) +
        (ret.map fun h => (rs.map fun r => if r.1.host = h then r.2 * spare c g q r.1 else 0).sum).sum ≤
        (rs.map fun r => r.2 * spare c g q r.1).sum := by
      unfold sumJobs
      rw [← sum_swap rs c.jobs.zipIdx (fun r y => r.2 * adds y.1 r.1 (f y.2)),
        sum_swap ret rs (fun h r => if r.1.host = h then r.2 * spare c g q r.1 else 0), ← sum_map_add]
      refine sum_map_le fun r hr => ?_
      have o := List.all_eq_true.mp ok r hr
      simp only [bne_iff_ne] at o
      have b := row_room k a m (mem r hr) o
      have one := sum_point r1 r.1.host (r.2 * spare c g q r.1)
      rw [sum_mul]
      have b := Nat.mul_le_mul_left r.2 b
      unfold sumJobs at b
      by_cases s : r.1.host ∈ ret
      · simp only [s, ite_true, Nat.mul_zero] at b one
        omega
      · simp only [s, ite_false] at b one
        omega
    have th := threshold k a pos (shut c g q p rs) p.t
    have both : (ret.map (shut c g q p rs)).sum =
        (ret.map fun h => sumJobs c fun x i => if x.src = h then push c g q p rs x i else 0).sum +
        (ret.map fun h => (rs.map fun r => if r.1.host = h then r.2 * spare c g q r.1 else 0).sum).sum :=
      sum_map_add _ _ _
    omega

/-! A direct order seen from outside: m says which VMs have moved so far. -/

def place (f : Nat → Nat) (m : Nat → Bool) (x : VM) (i : Nat) : Nat := if m i then f i else x.src

structure Track (c : Case) (f : Nat → Nat) (s : State) (m : Nat → Bool) : Prop where
  loc : s.loc = c.jobs.zipIdx.map fun p => place f m p.1 p.2
  left : ∀ F : Nat × Nat → Nat, (s.left.map F).sum =
    sumJobs c fun x i => if m i = true ∧ x.src ≠ 0 then F (i, x.src) else 0

theorem sum_update {xs : List VM} {n v : Nat} {x : VM} {g h : VM → Nat → Nat} (at_v : xs[v]? = some x)
    (same : ∀ y i, i ≠ n+v → h y i = g y i) (zero : g x (n+v) = 0) :
    ((xs.zipIdx n).map fun p => h p.1 p.2).sum = h x (n+v) + ((xs.zipIdx n).map fun p => g p.1 p.2).sum := by
  induction xs generalizing n v with
  | nil => simp at at_v
  | cons y ys ih =>
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    cases v with
    | zero =>
      have e : y = x := by simpa using at_v
      subst e
      have : ((ys.zipIdx (n+1)).map fun p => h p.1 p.2) = (ys.zipIdx (n+1)).map fun p => g p.1 p.2 := by
        apply List.map_congr_left
        intro p hp
        have := (List.mem_zipIdx hp).1
        exact same _ _ (by omega)
      rw [this]
      simp only [Nat.add_zero] at zero ⊢
      omega
    | succ v =>
      have e : n+1+v = n+(v+1) := by omega
      have := ih (n := n+1) (v := v) (by simpa using at_v) (by rw [e]; exact same) (by rw [e]; exact zero)
      rw [this, e]
      simp only [same y n (by omega)]
      omega

theorem Track.get {s : State} {m : Nat → Bool} (t : Track c f s m) (i : Nat) :
    s.loc[i]? = c.jobs[i]?.map fun x => place f m x i := by
  simp [t.loc, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

theorem Track.live {s : State} {m : Nat → Bool} (t : Track c f s m) (l : Limit) :
    live (c.plan f ret) s l = sumJobs c fun x i => (if place f m x i = l.host then qty x l else 0) +
      (if m i = true ∧ x.src ≠ 0 ∧ x.src = l.host then keep x l else 0) := by
  rw [Placement.live, t.left, t.loc, plan_jobs, List.zip_map', List.map_map, sumJobs_add]
  congr 1
  · simp [sumJobs, Function.comp_def, put, qty, held]
  · unfold sumJobs
    congr 1
    apply List.map_congr_left
    intro p hp
    have hp := List.mem_zipIdx_iff_getElem?.mp hp
    by_cases a : m p.2 = true <;> by_cases b : p.1.src = 0 <;> by_cases d : p.1.src = l.host <;>
      simp_all [put, keep, held]

theorem track_step {s e : State} {m : Nat → Bool} (t : Track c f s m) {w : Nat}
    (h : step (c.plan f ret) s (.put w (((c.plan f ret).jobs[w]?.map VM.dst).getD 0)) = some e) :
    ∃ x, c.jobs[w]? = some x ∧ m w = false ∧ f w ≠ 0 ∧ f w ∉ ret ∧
      allowedArrival (c.plan f ret) s e w (f w) = true ∧ Track c f e (fun i => m i || i == w) := by
  rw [get_plan] at h
  cases k : c.jobs[w]? with
  | none => simp [step, allowedArrival, k, get_plan] at h
  | some x =>
    simp only [k, Option.map_some, Option.getD_some, step, show (put f x w).dst = f w from rfl] at h
    split at h
    · rename_i ok
      rw [Bool.and_eq_true] at ok
      obtain ⟨at_w, ok⟩ := ok
      have he : arrive (c.plan f ret) s w (f w) = e := by simpa using h
      rw [he] at ok
      rw [t.get, k] at at_w
      have mw : m w = false := by
        cases q : m w with
        | false => rfl
        | true => simp [place, q] at at_w
      have hostok := ok
      simp only [allowedArrival, get_plan, k, Option.map_some, Bool.and_eq_true, okHost, bne_iff_ne] at hostok
      refine ⟨x, rfl, mw, hostok.1.1.1.1.1, ?_, ok, ?_⟩
      · have := hostok.1.1.2
        simpa [Case.plan] using this
      · have old : s.loc[w]?.getD 0 = x.src := by simp [t.get, k, place, mw]
        have loc : s.loc.set w (f w) = c.jobs.zipIdx.map fun p => place f (fun i => m i || i == w) p.1 p.2 := by
          apply List.ext_getElem?
          intro i
          rw [List.getElem?_set, t.get]
          by_cases e : w = i
          · subst e
            have := (List.getElem?_eq_some_iff.mp k).1
            simp [t.loc, this, place]
          · have e' : i ≠ w := fun h => e h.symm
            simp [e, e', place, List.getElem?_zipIdx, Function.comp_def]
        have more (F : Nat × Nat → Nat) :
            (sumJobs c fun y i => if (m i || i == w) = true ∧ y.src ≠ 0 then F (i, y.src) else 0) =
            (if x.src ≠ 0 then F (w, x.src) else 0) +
              sumJobs c fun y i => if m i = true ∧ y.src ≠ 0 then F (i, y.src) else 0 := by
          have := sum_update (n := 0) (g := fun y i => if m i = true ∧ y.src ≠ 0 then F (i, y.src) else 0)
            (h := fun y i => if (m i || i == w) = true ∧ y.src ≠ 0 then F (i, y.src) else 0) k
            (by intro y i ne; simp [show i ≠ w by omega]) (by simp [mw])
          simpa [sumJobs] using this
        rw [← he, arrive]
        simp only [old]
        by_cases z : x.src = 0
        · rw [ite_eq_right (by simp [z])]
          exact ⟨loc, fun F => by rw [more, t.left]; simp [z]⟩
        · rw [ite_eq_left (by simp [z])]
          exact ⟨loc, fun F => by rw [more, List.map_cons, List.sum_cons, t.left]; simp [z]⟩
    · contradiction

/-- One VM's part of a host's load, whether or not it has moved. -/
theorem share_le {A B M : Bool} {src h goal k w : Nat} (z : h ≠ 0) (a : A = true → (if M then goal else src) = h)
    (b : B = true → M = true ∧ goal = h) (ab : A = true → B = true → False) (s : A = true → src = h) :
    (if src = h then k else 0) + ((if A then w else 0) + if B then (if src = h then w else k+w) else 0) ≤
      (if (if M then goal else src) = h then k+w else 0) +
      (if M = true ∧ src ≠ 0 ∧ src = h then k else 0) := by
  cases A <;> cases B <;> cases M <;> by_cases i : src = h <;> simp_all <;> omega

theorem blocked_sound (a : Agrees c q f) {s e : State} {m : Nat → Bool} {there vs : List Nat} {v : Nat} {x : VM}
    (t : Track c f e (fun i => m i || i == v)) (hx : c.jobs[v]? = some x) (hv : v ∈ vs) (away : x.src ≠ f v)
    (z : f v ≠ 0) (open_ : f v ∉ ret) (gone : ∀ u ∈ there, m u = true) (wait : ∀ u ∈ vs, m u = false)
    (b : blocked c q there vs v (f v) x = true) : allowedArrival (c.plan f ret) s e v (f v) = false := by
  cases ok : allowedArrival (c.plan f ret) s e v (f v) with
  | false => rfl
  | true =>
    exfalso
    simp only [allowedArrival, get_plan, hx, Option.map_some, Bool.and_eq_true, List.all_eq_true] at ok
    obtain ⟨⟨_, rows⟩, pairs⟩ := ok
    have stays {y : VM} {u : Nat} (hy : c.jobs[u]? = some y) (n : u ≠ v)
        (r : (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) = true) :
        place f (fun i => m i || i == v) y u = f v := by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at r
      rcases r.2 with r2 | r2
      · simp [place, wait u r2, n, r.1]
      · have := a.val (i := u) (h := f v) (by simpa using r2.1)
        unfold place
        split
        · exact this
        · exact r.1
    have came {y : VM} {u : Nat} (r : (there.contains u && q.contains (u, f v)) = true) :
        (m u || u == v) = true ∧ f u = f v := by
      simp only [Bool.and_eq_true, List.contains_iff_mem] at r
      exact ⟨by simp [gone u r.1], a.val (by simpa using r.2)⟩
    simp only [blocked, Bool.or_eq_true, List.any_eq_true] at b
    rcases b with ⟨l, hl, b⟩ | ⟨⟨p1, p2⟩, hp, b⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.or_eq_true] at b
      obtain ⟨⟨host, need⟩, b⟩ := b
      have row := rows l hl
      rw [show qty (put f x v) l = qty x l from rfl, over_plan] at row
      simp only [Bool.or_eq_true, bne_iff_ne, host, ne_eq, not_true_eq_false, false_or, Bool.and_eq_true,
        beq_iff_eq, need, Bool.not_eq_true', decide_eq_true_eq] at row
      obtain ⟨⟨no, fits⟩, _⟩ := row
      rcases b with b | b
      · rw [b] at no
        contradiction
      · have low : qty x l + (base c l + sumJobs c fun y u =>
            (if (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) && u != v
              then here y l else 0) +
            if (there.contains u && q.contains (u, f v)) && u != v then adds y l (f v) else 0) ≤
            Placement.live (c.plan f ret) e l := by
          rw [t.live]
          have base_le : base c l ≤ sumJobs c fun y _ => if y.src = l.host then keep y l else 0 := by
            unfold base
            split
            · omega
            · exact Nat.le_refl _
          refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right base_le _) _) ?_
          rw [← sumJobs_add]
          have one := sum_update (n := 0) (xs := c.jobs) (v := v) (x := x)
            (g := fun y u => if u = v then 0 else (if y.src = l.host then keep y l else 0) +
              ((if (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) && u != v
                then here y l else 0) +
              if (there.contains u && q.contains (u, f v)) && u != v then adds y l (f v) else 0))
            (h := fun y u => if u = v then qty x l else (if y.src = l.host then keep y l else 0) +
              ((if (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) && u != v
                then here y l else 0) +
              if (there.contains u && q.contains (u, f v)) && u != v then adds y l (f v) else 0))
            hx (by intro y i n; simp [show i ≠ v by omega]) (by simp)
          simp only [Nat.zero_add, ite_true] at one
          refine Nat.le_trans (Nat.add_le_add_left (sumJobs_le (c := c) (h := fun y u => if u = v then 0 else
              (if y.src = l.host then keep y l else 0) +
              ((if (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) && u != v
                then here y l else 0) +
              if (there.contains u && q.contains (u, f v)) && u != v then adds y l (f v) else 0)) ?_) _) ?_
          · intro y u hy
            by_cases n : u = v
            · subst n
              have : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
              subst this
              simp [host, away]
            · simp [n]
          · unfold sumJobs
            rw [← one]
            refine sumJobs_le (c := c) (g := fun y u => if u = v then qty x l else
              (if y.src = l.host then keep y l else 0) +
              ((if (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) && u != v
                then here y l else 0) +
              if (there.contains u && q.contains (u, f v)) && u != v then adds y l (f v) else 0)) (h := fun y u =>
              (if place f (fun i => m i || i == v) y u = l.host then qty y l else 0) +
              (if (m u || u == v) = true ∧ y.src ≠ 0 ∧ y.src = l.host then keep y l else 0)) fun y u hy => ?_
            by_cases n : u = v
            · subst n
              have : y = x := by rw [hx] at hy; exact (Option.some.inj hy).symm
              subst this
              simp [place, host]
            · have e : qty y l = keep y l + here y l := Nat.mul_add _ _ _
              have s1 := stays hy n
              have s2 := came (y := y) (u := u)
              have apart_ : (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) = true →
                  (there.contains u && q.contains (u, f v)) = true → False := by
                intro i j
                simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at i j
                rcases i.2 with i | i
                · have := gone u j.1
                  rw [wait u i] at this
                  contradiction
                · simp [j.1] at i
              have src : (y.src == f v && (vs.contains u || (q.contains (u, f v) && !there.contains u))) = true →
                  y.src = f v := fun i => by simpa using (Bool.and_eq_true_iff.mp i).1
              rw [host]
              have nn : (u != v) = true := by simpa using n
              rw [ite_eq_right n]
              simp only [nn, Bool.and_true, adds, host, ite_true, e]
              exact share_le z s1 s2 apart_ src
        have fits : load (c.plan f ret) e l ≤ l.cap := fits
        rw [load, ite_eq_right (by simp [Case.plan, host, open_])] at fits
        exact Nat.not_lt_of_ge (Nat.le_trans low fits) (of_decide_eq_true b)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at b
      obtain ⟨⟨side, ne⟩, b⟩ := b
      have pair := pairs _ hp
      have at_v : e.loc[v]? = some (f v) := by
        rw [t.get, hx]
        simp [place]
      have at_u : e.loc[if p1 = v then p2 else p1]? = some (f v) := by
        have n : (if p1 = v then p2 else p1) ≠ v := by split <;> omega
        generalize (if p1 = v then p2 else p1) = u at b n ⊢
        rcases b with b | b
        · obtain ⟨m1, e1⟩ := came (y := x) (by simpa using b)
          obtain ⟨y, hy⟩ := (a.job (i := u) (h := f v) (by simpa using b.2)).2
          rw [t.get, hy]
          simp [place, m1, e1]
        · rw [Option.any_eq_true] at b
          obtain ⟨y, hy, r⟩ := b
          rw [t.get, hy, Option.map_some, stays hy n r]
      rcases side with s1 | s1
      · subst s1
        rw [ite_eq_left rfl] at at_u
        simp [separatedAt, at_u, at_v, z] at pair
      · subst s1
        rw [ite_eq_right ne] at at_u
        simp [separatedAt, at_u, at_v, z] at pair

theorem jam_run (a : Agrees c q f) {n : Nat} : ∀ {there vs ops : List Nat} {s e : State} {m : Nat → Bool},
    jam c q n there vs = true → Track c f s m → (∀ u ∈ there, m u = true) → (∀ u ∈ vs, m u = false) →
    run (c.plan f ret) s (ops.map fun v => .put v (((c.plan f ret).jobs[v]?.map VM.dst).getD 0)) = some e →
    e.loc ≠ (c.plan f ret).jobs.map VM.dst := by
  induction n with
  | zero => intro _ _ _ _ _ _ j; simp [jam] at j
  | succ n ih =>
    intro there vs ops
    induction ops with
    | nil =>
      intro s e m j t _ wait h ends
      have h : s = e := by simpa [run] using h
      subst h
      simp only [jam, Bool.and_eq_true, List.all_eq_true] at j
      cases vs with
      | nil => simp at j
      | cons v vs =>
        have k := j.2 v (by simp)
        obtain ⟨p, hp, k⟩ := List.any_eq_true.mp k
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k
        obtain ⟨⟨k1, k2⟩, k3⟩ := k
        obtain ⟨val, x, hx⟩ := a.job hp
        rw [k1] at val hx
        rw [hx] at k3
        simp only [Bool.and_eq_true, bne_iff_ne] at k3
        have : s.loc[v]? = ((c.plan f ret).jobs.map VM.dst)[v]? := by rw [ends]
        rw [t.get, List.getElem?_map, get_plan, hx] at this
        simp [place, wait v (by simp), put, val] at this
        exact k3.1 this
    | cons w ops more =>
      intro s e m j t gone wait h
      rw [List.map_cons, run] at h
      obtain ⟨s', st, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x, hx, mw, z, op, ok, t'⟩ := track_step t st
      by_cases mem : w ∈ vs
      · have j' := j
        simp only [jam, Bool.and_eq_true, List.all_eq_true] at j'
        obtain ⟨p, hp, k⟩ := List.any_eq_true.mp (j'.2 w mem)
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k
        obtain ⟨⟨k1, k2⟩, k3⟩ := k
        have val := (a.job hp).1
        rw [k1] at val
        rw [hx, ← val] at k3
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at k3
        rcases k3.2 with b | b
        · rw [blocked_sound a t' hx mem k3.1 z op gone wait b] at ok
          contradiction
        · refine ih b t' ?_ ?_ h
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · simp
            · simp [gone u hu]
          · intro u hu
            have := List.mem_filter.mp hu
            simp only [bne_iff_ne] at this
            simp [wait u this.1, this.2]
      · refine more j t' ?_ ?_ h
        · intro u hu; simp [gone u hu]
        · intro u hu
          have : u ≠ w := fun e => mem (e ▸ hu)
          simp [wait u hu, this]

theorem jam_sound (a : Agrees c q f) (m : Meets c g f ret) (vs : List Nat) :
    ending c g q (.jam vs) = false := by
  cases e : ending c g q (.jam vs) with
  | false => rfl
  | true =>
    exfalso
    simp only [ending, Bool.and_eq_true] at e
    obtain ⟨ops, s, h, ends⟩ := m.2.2.2 e.1
    refine jam_run a e.2 (m := fun _ => false) ⟨?_, ?_⟩ (by simp) (by simp) h ends
    · apply List.ext_getElem?
      intro i
      simp [startState, plan_jobs, List.getElem?_zipIdx, Function.comp_def, put, place]
    · intro F
      simp [startState, sumJobs, zero_sum]

theorem ending_sound (k : Good c f ret) (m : Meets c g f ret) (q : Known) (r : Ending) (a : Agrees c q f) :
    ending c g q r = false := by
  cases r with
  | base r => exact reason_sound k a r
  | roof i => exact roof_sound k a m i
  | full ks => exact full_sound k a m ks
  | price p => exact price_sound k a m p
  | jam vs => exact jam_sound a m vs
end

theorem unmet_sound {c : Case} {g : Goal} {script : List (Item Ending)} (h : unmet c g script = true) : Unmet c g :=
  fun _ _ k m => closes_sound k (ending_sound k m) h

/-- (u, k, n/d) is a lower bound in lexicographic order on every plan's weight
left unplaced, cost and peak, with `Score` as in the plan checker. With o it
speaks only of plans whose moves have a direct order. -/
def Best (c : Case) (w : List Nat) (u k n d : Nat) (o : Bool) : Prop :=
  ∀ f ret, Good c f ret → (o = true → Direct (c.plan f ret)) →
    ∀ m n' d' k', Score (c.plan f ret) (direct (c.plan f ret)) m n' d' k' →
      u < lost c w f ∨ (u = lost c w f ∧ (k < k' ∨ (k = k' ∧ n * d' ≤ n' * d)))

/-- The first two objectives of `Best`. -/
def Cheapest (c : Case) (w : List Nat) (u k : Nat) (o : Bool) : Prop :=
  ∀ f ret, Good c f ret → (o = true → Direct (c.plan f ret)) →
    u < lost c w f ∨ (u = lost c w f ∧ k ≤ ((moved (c.plan f ret)).map VM.cost).sum)

/-- Some final assignments may exist, but none can be reached by moving each VM once. -/
def NoOrder (c : Case) : Prop := ∀ f ret, Good c f ret → ¬ Direct (c.plan f ret)

theorem no_order {c : Case} {script : List (Item Ending)}
    (h : unmet c ⟨[], none, none, none, true⟩ script = true) : NoOrder c :=
  fun f ret g d => unmet_sound h f ret g ⟨by simp, by simp, by simp, fun _ => d⟩

theorem cheapest {c : Case} {w : List Nat} {u k : Nat} {o : Bool}
    (h1 : u = 0 ∨ Unmet c ⟨w, some (u-1), none, none, o⟩)
    (h2 : k = 0 ∨ Unmet c ⟨w, some u, some (k-1), none, o⟩) : Cheapest c w u k o := by
  intro f ret g j
  rcases Nat.lt_trichotomy u (lost c w f) with l | l | l
  · exact Or.inl l
  · refine Or.inr ⟨l, ?_⟩
    rcases h2 with z | h2
    · omega
    · refine Nat.le_of_not_lt fun b => h2 f ret g ⟨?_, ?_, ?_, j⟩
      · rintro _ ⟨⟩; exact Nat.le_of_eq l.symm
      · rintro _ ⟨⟩; omega
      · rintro _ ⟨⟩
  · exfalso
    rcases h1 with z | h1
    · omega
    · refine h1 f ret g ⟨?_, ?_, ?_, j⟩
      · rintro _ ⟨⟩; show lost c w f ≤ u - 1; omega
      · rintro _ ⟨⟩
      · rintro _ ⟨⟩

theorem best {c : Case} {w : List Nat} {u k n d : Nat} {o : Bool} (h : Cheapest c w u k o)
    (h3 : n = 0 ∨ Unmet c ⟨w, some u, some k, some (n,d), o⟩) : Best c w u k n d o := by
  intro f ret g j m n' d' k' s
  rcases h f ret g j with l | ⟨e, l⟩
  · exact Or.inl l
  · refine Or.inr ⟨e, ?_⟩
    rw [← s.2.1] at l
    rcases Nat.lt_or_eq_of_le l with l | l
    · exact Or.inl l
    · refine Or.inr ⟨l, ?_⟩
      rcases h3 with z | h3
      · simp [z]
      · refine Nat.le_of_not_lt fun b => h3 f ret g ⟨?_, ?_, ?_, j⟩
        · rintro _ ⟨⟩; exact Nat.le_of_eq e.symm
        · rintro _ ⟨⟩; rw [← s.2.1]; exact Nat.le_of_eq l.symm
        · rintro _ ⟨⟩; exact ⟨n', d', s.2.2.1, b, s.2.2.2.1⟩

#print axioms unmet_sound
#print axioms no_order
#print axioms best
end Placement
