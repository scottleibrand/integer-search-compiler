/-! Certificates that no final assignment scores better. A `Goal` adds bounds on
the weight left unplaced, the move cost and the peak. `best` turns one refuted
goal per objective into a lexicographic optimum over every plan. -/
namespace Placement

structure Goal where
  weights : List Nat
  missed : Option Nat
  cost : Option Nat
  peak : Option (Nat × Nat)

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
  ∀ p, g.peak = some p → Below c f ret p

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
  pools : List Nat
  rows : List (Nat × Nat)
  t : Nat
  big : Nat

inductive Ending where
  | base (r : Reason)
  | roof (k : Nat)
  | full (ks : List Nat)
  | price (p : Price)

def priced (c : Case) (p : Price) : List (Limit × Nat) :=
  p.rows.filterMap fun r => c.limits[r.1]?.map fun l => (l, r.2)

/-- Load that x adds to a limit by being on h, beyond what the host starts with. -/
def adds (x : VM) (l : Limit) (h : Nat) : Nat :=
  if l.host = h ∧ ¬ (l.sticky = true ∧ x.src = h) then qty x l else 0

def pay (c : Case) (g : Goal) (p : Price) (rs : List (Limit × Nat)) (x : VM) (i h : Nat) : Nat :=
  if h = 0 then
    (if x.optional then p.missed * g.weights[i]?.getD 0 else 0) +
      ((c.pools.zip p.pools).map fun z => if x.pool = z.1.id then z.2 else 0).sum
  else (if x.src ≠ 0 ∧ x.src ≠ h then p.cost * x.cost + p.move else 0) +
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
  roof c g q l - if l.sticky then start c l else 0

/-- What retiring h is worth. -/
def shut (c : Case) (g : Goal) (q : Known) (p : Price) (rs : List (Limit × Nat)) (h : Nat) : Nat :=
  (sumJobs c fun x i => if x.src = h then push c g q p rs x i else 0) +
    (rs.map fun r => if r.1.host = h then r.2 * spare c g q r.1 else 0).sum

def ending (c : Case) (g : Goal) (q : Known) : Ending → Bool
  | .base r => reason c q r
  | .roof k => match c.limits[k]? with
    | none => false
    | some l => l.host != 0 && (!l.sticky || used q l.host) && decide (roof c g q l < least c q l)
  | .full ks =>
    let ls := ks.filterMap fun k => c.limits[k]?
    decide (ls.map Limit.host).Nodup && decide (c.remove < ls.length) &&
    ls.all fun l => l.sticky && decide (roof c g q l < start c l)
  | .price p =>
    let rs := priced c p
    c.online.all (· != 0) && (g.missed.isSome || p.missed == 0) && (g.cost.isSome || p.cost == 0) &&
    (c.maxMoves.isSome || p.move == 0) &&
    rs.all (fun r => r.1.host != 0) &&
    decide (p.missed * g.missed.getD 0 + p.cost * g.cost.getD 0 + p.move * c.maxMoves.getD 0 +
      ((c.pools.zip p.pools).map fun z => z.2 * z.1.remove).sum +
      (rs.map fun r => r.2 * spare c g q r.1).sum +
      (if p.t = 0 then 0 else
        ((c.online.filter fun h => !used q h).map fun h => p.t - shut c g q p rs h).sum) <
      (sumJobs c fun x i => floor c g q p rs x i) + c.remove * p.t)

def unmet (c : Case) (g : Goal) (script : List (Item Ending)) : Bool := closes c (ending c g) script

section
variable {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known} {g : Goal}

theorem sum_mul {α : Type} (xs : List α) (k : Nat) (h : α → Nat) :
    (xs.map fun x => k * h x).sum = k * (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, Nat.mul_add]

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
      obtain ⟨n, d, dp, lt, all⟩ := m.2.2 p hp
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
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at e
      have lo := least_le k a l e.1.1 (fun s => by simpa [s] using e.1.2)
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
      simp only [Bool.and_eq_true, decide_eq_true_eq] at b
      obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hl
      refine Decidable.byContradiction fun n => ?_
      have w := roof_ok k a m (List.mem_of_getElem? hi)
      rw [load_sticky l b.1 n] at w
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
      exact absurd (e.1 ▸ r) (placed k h (e.1 ▸ z)).2.2
    · omega
  · rename_i r
    have top := roof_ok k a m hl
    unfold spare
    cases t : l.sticky with
    | false =>
      rw [load_loose l t] at top
      simp only [Bool.false_eq_true, ite_false, Nat.sub_zero]
      refine Nat.le_trans (sumJobs_le fun x i _ => ?_) top
      by_cases e : l.host = f i <;> simp [adds, t, e, eq_comm]
    | true =>
      rw [load_sticky l t r] at top
      simp only [ite_true]
      have : (sumJobs c fun x i => adds x l (f i)) ≤
          sumJobs c fun x i => if f i ≠ 0 ∧ x.src ≠ f i ∧ f i = l.host then qty x l else 0 := by
        refine sumJobs_le fun x i _ => ?_
        by_cases e : l.host = f i
        · by_cases d : x.src = f i <;> simp [adds, t, e, d, e ▸ z]
        · simp [adds, e]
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
      (((c.pools.zip p.pools).map fun z => z.2 * if x.pool = z.1.id ∧ f i = 0 then 1 else 0).sum +
      (rs.map fun r => r.2 * adds x r.1 (f i)).sum))) := by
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
    by_cases s : x.src = 0 <;> by_cases d : x.src = f i <;> simp [z, s, d] <;> omega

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
    rw [sumJobs_add, sumJobs_add, sumJobs_add, sumJobs_add] at high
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

theorem ending_sound (k : Good c f ret) (m : Meets c g f ret) (q : Known) (r : Ending) (a : Agrees c q f) :
    ending c g q r = false := by
  cases r with
  | base r => exact reason_sound k a r
  | roof i => exact roof_sound k a m i
  | full ks => exact full_sound k a m ks
  | price p => exact price_sound k a m p
end

theorem unmet_sound {c : Case} {g : Goal} {script : List (Item Ending)} (h : unmet c g script = true) : Unmet c g :=
  fun _ _ k m => closes_sound k (ending_sound k m) h

/-- (u, k, n/d) is a lower bound in lexicographic order on every plan's weight
left unplaced, cost and peak, with `Score` as in the plan checker. -/
def Best (c : Case) (w : List Nat) (u k n d : Nat) : Prop :=
  ∀ f ret, Good c f ret → ∀ m n' d' k', Score (c.plan f ret) (direct (c.plan f ret)) m n' d' k' →
    u < lost c w f ∨ (u = lost c w f ∧ (k < k' ∨ (k = k' ∧ n * d' ≤ n' * d)))

/-- The first two objectives of `Best`. -/
def Cheapest (c : Case) (w : List Nat) (u k : Nat) : Prop :=
  ∀ f ret, Good c f ret →
    u < lost c w f ∨ (u = lost c w f ∧ k ≤ ((moved (c.plan f ret)).map VM.cost).sum)

theorem cheapest {c : Case} {w : List Nat} {u k : Nat}
    (h1 : u = 0 ∨ Unmet c ⟨w, some (u-1), none, none⟩)
    (h2 : k = 0 ∨ Unmet c ⟨w, some u, some (k-1), none⟩) : Cheapest c w u k := by
  intro f ret g
  rcases Nat.lt_trichotomy u (lost c w f) with l | l | l
  · exact Or.inl l
  · refine Or.inr ⟨l, ?_⟩
    rcases h2 with z | h2
    · omega
    · refine Nat.le_of_not_lt fun b => h2 f ret g ⟨?_, ?_, ?_⟩
      · rintro _ ⟨⟩; exact Nat.le_of_eq l.symm
      · rintro _ ⟨⟩; omega
      · rintro _ ⟨⟩
  · exfalso
    rcases h1 with z | h1
    · omega
    · refine h1 f ret g ⟨?_, ?_, ?_⟩
      · rintro _ ⟨⟩; show lost c w f ≤ u - 1; omega
      · rintro _ ⟨⟩
      · rintro _ ⟨⟩

theorem best {c : Case} {w : List Nat} {u k n d : Nat} (h : Cheapest c w u k)
    (h3 : n = 0 ∨ Unmet c ⟨w, some u, some k, some (n,d)⟩) : Best c w u k n d := by
  intro f ret g m n' d' k' s
  rcases h f ret g with l | ⟨e, l⟩
  · exact Or.inl l
  · refine Or.inr ⟨e, ?_⟩
    rw [← s.2.1] at l
    rcases Nat.lt_or_eq_of_le l with l | l
    · exact Or.inl l
    · refine Or.inr ⟨l, ?_⟩
      rcases h3 with z | h3
      · simp [z]
      · refine Nat.le_of_not_lt fun b => h3 f ret g ⟨?_, ?_, ?_⟩
        · rintro _ ⟨⟩; exact Nat.le_of_eq e.symm
        · rintro _ ⟨⟩; rw [← s.2.1]; exact Nat.le_of_eq l.symm
        · rintro _ ⟨⟩; exact ⟨n', d', s.2.2.1, b, s.2.2.2.1⟩

#print axioms unmet_sound
#print axioms best
end Placement
