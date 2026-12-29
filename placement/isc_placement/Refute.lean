/-! Certificates that no final assignment exists. `Case.plan` puts any
destinations and retired hosts into the same inputs. `refute` walks a proof
script and `no_plan` shows that an accepted script rules out every one. -/
namespace Placement

def Case.plan (c : Case) (f : Nat → Nat) (ret : List Nat) : Case :=
  { c with jobs := c.jobs.zipIdx.map fun p => { p.1 with dst := f p.2 }, retired := ret, trace := none }

/-- No choice of destinations and retired hosts satisfies the final-state model. -/
def NoPlan (c : Case) : Prop :=
  ∀ f ret, ¬ Fits (c.plan f ret) (direct (c.plan f ret))

abbrev Known := List (Nat × Nat)

/-- Mandatory VMs, which every plan must place. -/
def must (x : VM) : Bool := !x.optional && (x.pool == 0 || x.src == 0)

def options (c : Case) (x : VM) : List Nat :=
  (if must x then [] else [0]) ++ x.allowed.filter fun h => h != 0 && c.online.contains h

inductive Reason where
  | limit (k : Nat)
  | apart (k : Nat)
  | row (k : Nat)
  | pool (k : Nat)
  | hosts (hs : List Nat)
  | closed (ks : List Nat)
  | moves (t : Nat)
  | group (g cap : Nat)
  | room (d t : Nat) (hosts ends : List Nat)
  | spread (k : Nat) (js : List Nat)
  | entry (k j : Nat)

/-- A step of a proof script. R lists the ways a branch can end. -/
inductive Item (R : Type) where
  | branch (vm : Nat)
  | stop (why : R)

def sumJobs (c : Case) (g : VM → Nat → Nat) : Nat := (c.jobs.zipIdx.map fun p => g p.1 p.2).sum

def excused (c : Case) (l : Limit) : Bool := over c l && (!l.physical || l.cap != 0)

/-- The most a limit permits in a final state. -/
def most (c : Case) (l : Limit) : Nat := if excused c l then start c l else l.cap

def arrives (q : Known) (l : Limit) (x : VM) (i : Nat) : Bool :=
  q.contains (i, l.host) && x.src != l.host

/-- What the host's own VMs leave there even if they all go. -/
def base (c : Case) (l : Limit) : Nat :=
  if l.stay = 0 then 0 else sumJobs c fun x _ => if x.src = l.host then keep x l else 0

/-- Load that x adds to a limit by being on h, beyond `base`. -/
def adds (x : VM) (l : Limit) (h : Nat) : Nat :=
  if l.host = h then (if x.src = h then held x l * l.free else qty x l) else 0

def least (c : Case) (q : Known) (l : Limit) : Nat :=
  base c l + sumJobs c fun x i => if q.contains (i, l.host) then adds x l l.host else 0

def used (q : Known) (h : Nat) : Bool := q.any fun p => p.2 == h

/-- VMs that certainly migrate. -/
def goes (c : Case) (q : Known) (x : VM) (i : Nat) : Bool :=
  x.src != 0 && ((must x && !(options c x).contains x.src) ||
    q.any fun p => p.1 == i && p.2 != 0 && p.2 != x.src)

def rests (c : Case) (q : Known) (h : Nat) : Nat :=
  sumJobs c fun x i => if must x && x.src == h && !goes c q x i then 1 else 0

def inside (c : Case) (q : Known) (hs : List Nat) (x : VM) (i : Nat) : Bool :=
  (must x && (options c x).all hs.contains) || q.any fun p => p.1 == i && hs.contains p.2

/-- One row per host. The hosts in `ends` use their limit for the end of the plan. -/
def rows (c : Case) (d : Nat) (hs ends : List Nat) : List Limit :=
  c.limits.filter fun l => l.dim == d && hs.contains l.host && l.last == ends.contains l.host

def packed (c : Case) (p : Spread) (hs : List Nat) : Bool :=
  c.noWorse && decide (p.cap < crowd (ofService c p.service) hs VM.src)

/-- The most VMs of the service that a domain permits in a final state. -/
def crowdMost (c : Case) (p : Spread) (hs : List Nat) : Nat :=
  if packed c p hs then crowd (ofService c p.service) hs VM.src else p.cap

def reason (c : Case) (q : Known) : Reason → Bool
  | .limit k => match c.limits[k]? with
    | none => false
    | some l => l.host != 0 && (l.stay == 0 || used q l.host) &&
      (decide (most c l < least c q l) || (excused c l && c.jobs.zipIdx.any fun p =>
        arrives q l p.1 p.2 && decide (0 < qty p.1 l)))
  | .apart k => match c.apart[k]? with
    | none => false
    | some p => q.any fun a => a.1 == p.1 && a.2 != 0 && q.contains (p.2, a.2) &&
      !(c.noWorse && (c.jobs[p.1]?.map VM.src) == some a.2 && (c.jobs[p.2]?.map VM.src) == some a.2)
  | .row k => match c.forbidden[k]? with
    | none => false
    | some r => r.all q.contains
  | .pool k => match c.pools[k]? with
    | none => false
    | some p =>
      let n := sumJobs c fun x _ => if x.pool == p.id then 1 else 0
      let gone := sumJobs c fun x i => if x.pool == p.id && q.contains (i, 0) then 1 else 0
      let kept := sumJobs c fun x i => if x.pool == p.id && q.any (fun a => a.1 == i && a.2 != 0) then 1 else 0
      decide (p.remove < gone) || decide (n < kept + p.remove)
  | .hosts hs => decide hs.Nodup && hs.all (fun h => h != 0 && used q h) &&
    decide (c.online.length < hs.length + c.remove)
  | .closed ks =>
    let ls := ks.filterMap fun k => c.limits[k]?
    decide (ls.map Limit.host).Nodup && decide (c.remove < ls.length) &&
    ls.all fun l => l.host != 0 && decide (most c l < base c l)
  | .moves t => match c.maxMoves with
    | none => false
    | some k =>
      let free := c.online.filter fun h => !used q h
      c.online.all (· != 0) && decide (k + (free.map fun h => t - rests c q h).sum <
        (sumJobs c fun x i => if goes c q x i then 1 else 0) + c.remove * t)
  | .group g cap => c.moveCaps.contains (g, cap) &&
    decide (cap < sumJobs c fun x i => if goes c q x i && x.group == g then 1 else 0)
  | .room d t hs ends =>
    let rs := rows c d hs ends
    let unit := (rs.head?.map fun l => l.stay + l.free).getD 0
    rs.all (fun l => l.stay + l.free == unit) &&
    decide (rs.map Limit.host).Nodup && hs.all (fun h => h != 0 && (rs.map Limit.host).contains h) &&
    decide ((c.online.length - c.remove) * t + (rs.map fun l => most c l - t).sum <
      sumJobs c fun x i => if inside c q hs x i && x.pool == 0 then x.quantities[d]?.getD 0 * unit else 0)
  | .spread k js => match c.spreads[k]? with
    | none => false
    | some p =>
      let ds := js.filterMap fun j => p.domains[j]?
      decide ((ds.map (crowdMost c p)).sum <
        sumJobs c fun x i => if x.service == p.service && inside c q ds.flatten x i then 1 else 0)
  | .entry k j => match c.spreads[k]? with
    | none => false
    | some p => match p.domains[j]? with
      | none => false
      | some hs => packed c p hs && c.jobs.zipIdx.any fun a =>
        a.1.service == p.service && !hs.contains a.1.src && inside c q hs a.1 a.2

/-- Read one refutation of everything that agrees with q, and return the unread items. -/
def refute {R : Type} (c : Case) (ends : Known → R → Bool) : Nat → Known → List (Item R) → Option (List (Item R))
  | 0, _, _ => none
  | _, _, [] => none
  | _+1, q, .stop r :: rest => if ends q r then some rest else none
  | n+1, q, .branch v :: rest => match c.jobs[v]? with
    | none => none
    | some x => (options c x).foldlM (fun rest h => refute c ends n ((v,h)::q) rest) rest

def closes {R : Type} (c : Case) (ends : Known → R → Bool) (script : List (Item R)) : Bool :=
  match refute c ends (script.length+1) [] script with
  | some [] => true
  | _ => false

def refuted (c : Case) (script : List (Item Reason)) : Bool := closes c (reason c) script

end Placement
namespace Placement
section sums
variable {α : Type}

theorem sum_map_le {xs : List α} {g h : α → Nat} (le : ∀ x ∈ xs, g x ≤ h x) :
    (xs.map g).sum ≤ (xs.map h).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (le x (by simp)) (ih fun y hy => le y (by simp [hy]))

theorem sum_map_add (xs : List α) (g h : α → Nat) :
    (xs.map fun x => g x + h x).sum = (xs.map g).sum + (xs.map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]; omega

theorem sum_swap {β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    (xs.map fun x => (ys.map (g x)).sum).sum = (ys.map fun y => (xs.map fun x => g x y).sum).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih => simpa using ih
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, sum_map_add]

theorem sum_zero (xs : List α) : (xs.map fun _ => 0).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using ih

theorem sum_filter_le (xs : List α) (p : α → Bool) (g : α → Nat) :
    ((xs.filter p).map g).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem single_le {xs : List α} {x : α} (g : α → Nat) (h : x ∈ xs) : g x ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem sum_subset [DecidableEq α] {xs ys : List α} (g : α → Nat) (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    (xs.map g).sum ≤ (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have nd' := List.nodup_cons.mp nd
    have p := List.perm_cons_erase (sub x (by simp))
    have e : (ys.map g).sum = g x + ((ys.erase x).map g).sum := by
      simpa using (p.map g).sum_nat
    rw [e, List.map_cons, List.sum_cons]
    refine Nat.add_le_add_left (ih nd'.2 fun y hy => ?_) _
    exact (List.mem_erase_of_ne (fun h => nd'.1 (by rwa [← h]))).mpr (sub y (by simp [hy]))

theorem sum_filterMap {β : Type} (xs : List α) (F : α → Option β) (g : β → Nat) :
    ((xs.filterMap F).map g).sum = (xs.map fun x => ((F x).map g).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : F x <;> simp [h, ih]

theorem length_filter_sum (xs : List α) (p : α → Bool) :
    (xs.filter p).length = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h, ih]; omega
end sums

variable {c : Case} {f : Nat → Nat} {ret : List Nat}

def put (f : Nat → Nat) (x : VM) (i : Nat) : VM := { x with dst := f i }

theorem plan_jobs : (c.plan f ret).jobs = c.jobs.zipIdx.map fun p => put f p.1 p.2 := rfl

theorem sum_plan (g : VM → Nat) :
    ((c.plan f ret).jobs.map g).sum = sumJobs c fun x i => g (put f x i) := by
  simp [plan_jobs, sumJobs, List.map_map, Function.comp_def]

theorem sum_jobs (g : VM → Nat) : (c.jobs.map g).sum = sumJobs c fun x _ => g x := by
  have : c.jobs.map g = c.jobs.zipIdx.map fun p => g p.1 := by
    rw [show (fun p : VM × Nat => g p.1) = g ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
  rw [this, sumJobs]

theorem sumJobs_le {g h : VM → Nat → Nat} (le : ∀ x i, c.jobs[i]? = some x → g x i ≤ h x i) :
    sumJobs c g ≤ sumJobs c h :=
  sum_map_le fun p hp => le p.1 p.2 (List.mem_zipIdx_iff_getElem?.mp hp)

theorem sumJobs_add (g h : VM → Nat → Nat) :
    sumJobs c (fun x i => g x i + h x i) = sumJobs c g + sumJobs c h := sum_map_add _ _ _

theorem get_plan (i : Nat) : (c.plan f ret).jobs[i]? = c.jobs[i]?.map fun x => put f x i := by
  simp [plan_jobs, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

theorem start_plan (l : Limit) : start (c.plan f ret) l = start c l := by
  rw [start, sum_plan, start, sum_jobs]
  rfl

theorem over_plan (l : Limit) : over (c.plan f ret) l = over c l := by
  simp only [over, start_plan]; rfl

theorem zipIdx_plan : (c.plan f ret).jobs.zipIdx = c.jobs.zipIdx.map fun p => (put f p.1 p.2, p.2) := by
  apply List.ext_getElem?
  intro i
  simp [plan_jobs, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

/-- Everything placed on the host counts in full, and so does what the departed left. -/
theorem load_direct (l : Limit) (hr : l.stay = 0 ∨ l.host ∉ ret) :
    load (c.plan f ret) (direct (c.plan f ret)) l =
      (sumJobs c fun x i => if f i = l.host then qty x l else 0) +
      sumJobs c fun x i => if x.src ≠ 0 ∧ x.src ≠ f i ∧ x.src = l.host then keep x l else 0 := by
  have z (xs : List VM) (k : VM × Nat → Nat) :
      (xs.zip (xs.map VM.dst)).map k = xs.map fun x => k (x, x.dst) := by
    induction xs <;> simp_all
  rw [load, ite_eq_right (by simpa [Case.plan, Classical.or_iff_not_imp_left] using hr), live]
  congr 1
  · rw [show (direct (c.plan f ret)).loc = (c.plan f ret).jobs.map VM.dst from rfl, z, sum_plan]
    simp [put, qty, held]
  · simp only [direct, sum_filterMap]
    rw [zipIdx_plan, List.map_map, sumJobs]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hp := List.mem_zipIdx_iff_getElem?.mp hp
    simp only [Function.comp_def, put]
    by_cases a : p.1.src = 0 <;> by_cases b : p.1.src = f p.2 <;> by_cases d : p.1.src = l.host <;>
      simp_all [get_plan, put, keep, held]

theorem load_plan (l : Limit) (z : l.host ≠ 0) (hr : l.stay = 0 ∨ l.host ∉ ret) :
    load (c.plan f ret) (direct (c.plan f ret)) l = base c l + sumJobs c fun x i => adds x l (f i) := by
  have b : base c l = sumJobs c fun x _ => if x.src = l.host then keep x l else 0 := by
    unfold base
    split
    · rename_i s
      refine Eq.symm (Eq.trans (congrArg List.sum
        (List.map_congr_left (g := fun _ => 0) fun p _ => ?_)) (zero_sum c.jobs.zipIdx))
      simp [keep, s]
    · rfl
  rw [load_direct l hr, b, ← sumJobs_add, ← sumJobs_add]
  unfold sumJobs
  congr 1
  apply List.map_congr_left
  intro p _
  have e : qty p.1 l = held p.1 l * l.stay + held p.1 l * l.free := Nat.mul_add _ _ _
  simp only [adds, keep, e]
  by_cases a : f p.2 = l.host
  · by_cases b : p.1.src = l.host <;> simp [a, b, z]
  · have a' : l.host ≠ f p.2 := fun e => a e.symm
    by_cases b : p.1.src = l.host <;> simp [a, a', b, z]
end Placement
namespace Placement
variable {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known}

/-- A plan agrees with a partial assignment of existing VMs. -/
def Agrees (c : Case) (q : Known) (f : Nat → Nat) : Prop := ∀ p ∈ q, f p.1 = p.2 ∧ p.1 < c.jobs.length

theorem Agrees.val (a : Agrees c q f) {i h : Nat} (m : q.contains (i,h) = true) : f i = h :=
  (a (i,h) (by simpa using m)).1

theorem Agrees.job (a : Agrees c q f) {i h : Nat} (m : (i,h) ∈ q) :
    f i = h ∧ ∃ x, c.jobs[i]? = some x :=
  ⟨(a _ m).1, _, List.getElem?_eq_getElem (a _ m).2⟩

abbrev Good (c : Case) (f : Nat → Nat) (ret : List Nat) : Prop :=
  Fits (c.plan f ret) (direct (c.plan f ret))

theorem job_ok (g : Good c f ret) {i : Nat} {x : VM} (h : c.jobs[i]? = some x) :
    validJob (c.plan f ret) (put f x i) = true :=
  g.2.2.2.1 _ (List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, h]⟩)

theorem placed (g : Good c f ret) {i : Nat} {x : VM} (h : c.jobs[i]? = some x) (z : f i ≠ 0) :
    f i ∈ c.online ∧ f i ∈ x.allowed ∧ f i ∉ ret := by
  have := job_ok g h
  simp only [validJob, put, okHost, Case.plan] at this
  simp_all

theorem must_place (g : Good c f ret) {i : Nat} {x : VM} (h : c.jobs[i]? = some x)
    (m : must x = true) : f i ≠ 0 := by
  intro z
  have := job_ok g h
  simp only [validJob, put, Case.plan, must] at this m
  simp_all

theorem option_ok (g : Good c f ret) {i : Nat} {x : VM} (h : c.jobs[i]? = some x) :
    f i ∈ options c x := by
  by_cases z : f i = 0
  · have : must x = false := by
      cases m : must x with
      | false => rfl
      | true => exact absurd z (must_place g h m)
    simp [options, this, z]
  · have := placed g h z
    simp [options, z, this.1, this.2.1]

theorem before_ok (g : Good c f ret) {i : Nat} {x : VM} (h : c.jobs[i]? = some x)
    (p : x.pool = 0) : x.before = x.quantities := by
  have := job_ok g h
  simp only [validJob, put] at this
  simp_all

theorem excused_plan (l : Limit) : excused (c.plan f ret) l = excused c l := by
  simp only [excused, over_plan]

theorem within (g : Good c f ret) {l : Limit} (m : l ∈ c.limits) :
    load (c.plan f ret) (direct (c.plan f ret)) l ≤ most c l := by
  have w := g.2.2.2.2.2.2.1 l m
  unfold Within at w
  rw [show (over (c.plan f ret) l && (!l.physical || l.cap != 0)) = excused c l from excused_plan l,
    start_plan] at w
  unfold most
  split at w <;> simp_all

theorem no_arrival (g : Good c f ret) {l : Limit} (m : l ∈ c.limits) (e : excused c l = true)
    {i : Nat} {x : VM} (h : c.jobs[i]? = some x) (d : f i = l.host) (p : 0 < qty x l) : x.src = l.host := by
  have w := g.2.2.2.2.2.2.1 l m
  unfold Within at w
  rw [show (over (c.plan f ret) l && (!l.physical || l.cap != 0)) = excused c l from excused_plan l,
    e] at w
  exact w.2 (put f x i) (List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, h]⟩) d p

theorem least_le (g : Good c f ret) (a : Agrees c q f) (l : Limit) (z : l.host ≠ 0)
    (u : l.stay = 0 ∨ used q l.host = true) :
    least c q l ≤ load (c.plan f ret) (direct (c.plan f ret)) l := by
  have hr : l.stay = 0 ∨ l.host ∉ ret := by
    refine u.imp_right fun u => ?_
    obtain ⟨p, hp, e⟩ := List.any_eq_true.mp u
    obtain ⟨v, x, hx⟩ := a.job hp
    have v : f p.1 = l.host := v.trans (by simpa using e)
    have k := (placed g hx (by rw [v]; exact z)).2.2
    rwa [v] at k
  rw [load_plan l z hr, least]
  refine Nat.add_le_add_left (sumJobs_le fun x i _ => ?_) _
  split
  · rename_i h
    rw [a.val h]
    exact Nat.le_refl _
  · omega

theorem limit_sound (g : Good c f ret) (a : Agrees c q f) (k : Nat) : reason c q (.limit k) = false := by
  cases e : reason c q (.limit k) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i l hl
      have m := List.mem_of_getElem? hl
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, List.any_eq_true] at e
      obtain ⟨⟨z, u⟩, e⟩ := e
      rcases e with e | ⟨x, p, hp, r, pos⟩
      · have := least_le g a l z (by simpa using u)
        have := within g m
        omega
      · have j := List.mem_zipIdx_iff_getElem?.mp hp
        simp only [arrives, Bool.and_eq_true, bne_iff_ne] at r
        exact r.2 (no_arrival g m x j (a.val r.1) pos)

theorem apart_sound (g : Good c f ret) (a : Agrees c q f) (k : Nat) : reason c q (.apart k) = false := by
  cases e : reason c q (.apart k) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i p hp
      have w := g.2.2.2.2.2.1 p (List.mem_of_getElem? hp)
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at e
      obtain ⟨b, hb, ⟨⟨h1, z⟩, h2⟩, h3⟩ := e
      obtain ⟨v1, x, hx⟩ := a.job hb
      obtain ⟨v2, y, hy⟩ := a.job (show (p.2, b.2) ∈ q by simpa using h2)
      rw [h1] at v1 hx
      simp only [separated, separatedAt, List.getElem?_map, get_plan] at w
      simp only [hx, hy, v1, v2, put, Option.map_some, Case.plan] at w h3
      simp_all

theorem row_sound (g : Good c f ret) (a : Agrees c q f) (k : Nat) : reason c q (.row k) = false := by
  cases e : reason c q (.row k) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i r hr
      obtain ⟨p, hp, n⟩ := g.2.2.2.2.2.2.2.2.2.1 r (List.mem_of_getElem? hr)
      obtain ⟨v, x, hx⟩ := a.job (show (p.1, p.2) ∈ q by simpa using List.all_eq_true.mp e p hp)
      apply n
      simp [get_plan, hx, put, v]
end Placement
namespace Placement
variable {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known}

theorem pool_sound (g : Good c f ret) (a : Agrees c q f) (k : Nat) : reason c q (.pool k) = false := by
  cases e : reason c q (.pool k) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i p hp
      have w := g.2.2.2.2.1 p (List.mem_of_getElem? hp)
      simp only [poolOK, Bool.and_eq_true, beq_iff_eq] at w
      have total := w.1.2
      rw [List.filter_filter, length_filter_sum, length_filter_sum, sum_plan, sum_plan] at total
      simp only [Bool.or_eq_true, decide_eq_true_eq] at e
      have up : (sumJobs c fun x i => if x.pool == p.id && q.any (fun a => a.1 == i && a.2 != 0) then 1 else 0) ≤
          sumJobs c fun x i => if ((put f x i).dst != 0 && (put f x i).pool == p.id) then 1 else 0 := by
        refine sumJobs_le fun x i _ => ?_
        split
        · rename_i h
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at h
          obtain ⟨h, b, hb, r, z⟩ := h
          have := (a b hb).1
          rw [r] at this
          simp [put, h, this, z]
        · omega
      have down : (sumJobs c fun x i => if x.pool == p.id && q.contains (i, 0) then 1 else 0) +
          (sumJobs c fun x i => if ((put f x i).dst != 0 && (put f x i).pool == p.id) then 1 else 0) ≤
          sumJobs c fun x _ => if x.pool == p.id then 1 else 0 := by
        rw [← sumJobs_add]
        refine sumJobs_le fun x i _ => ?_
        by_cases h : q.contains (i,0) = true
        · have := a.val h
          simp only [put, this]
          split <;> simp_all
        · rw [Bool.not_eq_true] at h
          simp only [h, Bool.and_false, put]
          by_cases k : x.pool = p.id <;> simp [k]
          split <;> omega
      have same : (sumJobs c fun x i => if (put f x i).pool == p.id then 1 else 0) =
          sumJobs c fun x _ => if x.pool == p.id then 1 else 0 := rfl
      omega

theorem used_open (g : Good c f ret) (a : Agrees c q f) {h : Nat} (u : used q h = true) (z : h ≠ 0) :
    h ∈ c.online ∧ h ∉ ret := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp u
  obtain ⟨v, x, hx⟩ := a.job hp
  have v : f p.1 = h := v.trans (by simpa using e)
  have k := placed g hx (by rw [v]; exact z)
  rw [v] at k
  exact ⟨k.1, k.2.2⟩

/-- Distinct hosts in use, together with the retired ones, are all online. -/
theorem count_hosts (g : Good c f ret) {hs : List Nat} (nd : hs.Nodup)
    (ok : ∀ h ∈ hs, h ∈ c.online ∧ h ∉ ret) : hs.length + c.remove ≤ c.online.length := by
  have r1 : ret.Nodup := g.1
  have r2 : ret.length = c.remove := g.2.1
  have r3 : ∀ h ∈ ret, h ∈ c.online := g.2.2.1
  rw [← r2, ← List.length_append]
  refine List.Nodup.length_le_of_subset ?_ ?_
  · rw [List.nodup_append]
    exact ⟨nd, r1, fun x hx y hy e => (ok x hx).2 (e ▸ hy)⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact (ok x h).1
    · exact r3 x h

theorem hosts_sound (g : Good c f ret) (a : Agrees c q f) (hs : List Nat) :
    reason c q (.hosts hs) = false := by
  cases e : reason c q (.hosts hs) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason, Bool.and_eq_true, decide_eq_true_eq] at e
    have := count_hosts g e.1.1 fun h m => by
      have := List.all_eq_true.mp e.1.2 h m
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact used_open g a this.2 this.1
    omega

theorem goes_moves (g : Good c f ret) (a : Agrees c q f) {x : VM} {i : Nat} (h : c.jobs[i]? = some x)
    (w : goes c q x i = true) : x.src ≠ 0 ∧ f i ≠ 0 ∧ x.src ≠ f i := by
  simp only [goes, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.any_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at w
  obtain ⟨s, ⟨m, w⟩ | ⟨p, hp, ⟨r, z⟩, n⟩⟩ := w
  · refine ⟨s, must_place g h m, fun e => ?_⟩
    have := option_ok g h
    rw [← e] at this
    simp_all
  · have v := (a p hp).1
    rw [r] at v
    exact ⟨s, v ▸ z, fun e => n (v.symm.trans e.symm)⟩

theorem moves_sound (g : Good c f ret) (a : Agrees c q f) (t : Nat) : reason c q (.moves t) = false := by
  cases e : reason c q (.moves t) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i k hk
      have budget : (moved (c.plan f ret)).length ≤ k :=
        (g.2.2.2.2.2.2.2.1 k (by simp [Case.plan, hk])).1
      rw [moved, length_filter_sum, sum_plan] at budget
      simp only [Bool.and_eq_true, decide_eq_true_eq] at e
      obtain ⟨pos, e⟩ := e
      have r1 : ret.Nodup := g.1
      have r2 : ret.length = c.remove := g.2.1
      have r3 : ∀ h ∈ ret, h ∈ c.online := g.2.2.1
      -- Each retired host loses its remaining residents. Charge every VM once.
      have charge : (sumJobs c fun x i => if goes c q x i then 1 else 0) + (ret.map (rests c q)).sum ≤
          sumJobs c fun x i => if ((put f x i).src != 0 && (put f x i).dst != 0 &&
            (put f x i).src != (put f x i).dst) then 1 else 0 := by
        have : (ret.map (rests c q)).sum = sumJobs c fun x i =>
            (ret.map fun h => if must x && x.src == h && !goes c q x i then 1 else 0).sum := by
          unfold rests sumJobs
          exact sum_swap ret c.jobs.zipIdx (fun h p => if must p.1 && p.1.src == h && !goes c q p.1 p.2 then 1 else 0)
        rw [this, ← sumJobs_add]
        refine sumJobs_le fun x i h => ?_
        cases w : goes c q x i with
        | true =>
          have := goes_moves g a h w
          simp [put, this, sum_zero]
        | false =>
          have small : (ret.map fun h => if must x && x.src == h && !false then 1 else 0).sum ≤
              if must x = true ∧ x.src ∈ ret then 1 else 0 := by
            clear r2 r3 budget e g this
            induction ret with
            | nil => simp
            | cons y ys ih =>
              have nd := List.nodup_cons.mp r1
              have ih := ih nd.2
              simp only [List.map_cons, List.sum_cons, List.mem_cons]
              by_cases m : must x = true <;> by_cases d : x.src = y <;> simp_all
          by_cases m : must x = true ∧ x.src ∈ ret
          · have z := must_place g h m.1
            have s : x.src ≠ 0 := by
              have := List.all_eq_true.mp pos x.src (r3 _ m.2)
              simpa using this
            have d : x.src ≠ f i := fun e => (placed g h z).2.2 (e ▸ m.2)
            simp [put, z, s, d] at small ⊢
            exact Nat.le_trans small (by split <;> omega)
          · simp only [m, ite_false] at small
            simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
            omega
      have short : (ret.map fun h => t - rests c q h).sum ≤
          ((c.online.filter fun h => !used q h).map fun h => t - rests c q h).sum := by
        refine sum_subset _ r1 fun h hh => ?_
        rw [List.mem_filter]
        refine ⟨r3 h hh, ?_⟩
        cases u : used q h with
        | false => rfl
        | true =>
          have z : h ≠ 0 := by simpa using List.all_eq_true.mp pos h (r3 h hh)
          exact absurd hh (used_open g a u z).2
      have fill : ret.length * t ≤ (ret.map (rests c q)).sum + (ret.map fun h => t - rests c q h).sum := by
        clear r1 r2 r3 budget e g charge short
        induction ret with
        | nil => simp
        | cons y ys ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
          omega
      rw [r2] at fill
      omega
end Placement
namespace Placement
variable {c : Case} {f : Nat → Nat} {ret : List Nat} {q : Known}

/-- Everything placed on an open host counts against its limit. -/
theorem load_covers (l : Limit) (hr : l.host ∉ ret) :
    (sumJobs c fun x i => if f i = l.host ∧ x.pool = 0 then qty x l else 0) ≤
      load (c.plan f ret) (direct (c.plan f ret)) l := by
  rw [load_direct l (.inr hr)]
  refine Nat.le_trans (sumJobs_le fun x i _ => ?_) (Nat.le_add_right _ _)
  split <;> simp_all

theorem room_sound (g : Good c f ret) (a : Agrees c q f) (d t : Nat) (hs ends : List Nat) :
    reason c q (.room d t hs ends) = false := by
  cases e : reason c q (.room d t hs ends) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨same, nd⟩, cover⟩, e⟩ := e
    have same : ∀ l ∈ rows c d hs ends, l.stay + l.free =
        ((rows c d hs ends).head?.map fun l => l.stay + l.free).getD 0 := by simpa using same
    generalize ((rows c d hs ends).head?.map fun l => l.stay + l.free).getD 0 = unit at same e
    have cover := List.all_eq_true.mp cover
    have dim : ∀ l ∈ rows c d hs ends, l ∈ c.limits ∧ l.dim = d ∧ l.host ∈ hs := by
      intro l hl
      simp only [rows, List.mem_filter, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hl
      exact ⟨hl.1, hl.2.1.1, hl.2.1.2⟩
    have zero : ∀ l ∈ rows c d hs ends, l.host ≠ 0 := by
      intro l hl
      have := cover l.host (dim l hl).2.2
      simp only [Bool.and_eq_true, bne_iff_ne] at this
      exact this.1
    generalize rows c d hs ends = rs at nd cover dim zero same e
    -- Give each VM that must stay inside the pool to the row of its host.
    have give : (sumJobs c fun x i => if inside c q hs x i && x.pool == 0 then x.quantities[d]?.getD 0 * unit else 0) ≤
        (rs.map fun l => sumJobs c fun x i => if f i = l.host ∧ x.pool = 0 then qty x l else 0).sum := by
      have sw := sum_swap rs c.jobs.zipIdx
        (fun l p => if f p.2 = l.host ∧ p.1.pool = 0 then qty p.1 l else 0)
      unfold sumJobs
      rw [sw]
      refine sumJobs_le (c := c) (g := fun x i => if inside c q hs x i && x.pool == 0 then x.quantities[d]?.getD 0 * unit else 0)
        (h := fun x i => (rs.map fun l => if f i = l.host ∧ x.pool = 0 then qty x l else 0).sum) fun x i h => ?_
      split
      · rename_i k
        simp only [Bool.and_eq_true, beq_iff_eq] at k
        have mem : f i ∈ hs := by
          have w := k.1
          simp only [inside, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at w
          rcases w with w | ⟨p, hp, r, w⟩
          · simpa using List.all_eq_true.mp w.2 (f i) (option_ok g h)
          · have := (a p hp).1
            rw [r] at this
            rw [this]
            simpa using w
        have r := cover (f i) mem
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at r
        obtain ⟨_, l, hl, r⟩ := r
        have := single_le (fun l => if f i = l.host ∧ x.pool = 0 then qty x l else 0) hl
        simpa [r, k.2, qty, held, (dim l hl).2.1, same l hl] using this
      · omega
    let live := rs.filter fun l => c.online.contains l.host && !ret.contains l.host
    have bound : (rs.map fun l => sumJobs c fun x i => if f i = l.host ∧ x.pool = 0 then qty x l else 0).sum ≤
        (live.map fun l => most c l).sum := by
      have : (live.map fun l => most c l).sum =
          (rs.map fun l => if c.online.contains l.host && !ret.contains l.host then most c l else 0).sum := by
        clear give e nd cover dim zero same
        simp only [live]
        clear live
        induction rs with
        | nil => rfl
        | cons l ls ih =>
          rw [List.filter_cons]
          split <;> simp_all
      rw [this]
      refine sum_map_le fun l hl => ?_
      split
      · rename_i k
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
          decide_eq_false_iff_not] at k
        exact Nat.le_trans (load_covers l k.2) (within g (dim l hl).1)
      · rename_i k
        refine Nat.le_of_eq (Nat.eq_zero_of_le_zero ?_)
        refine Nat.le_trans (sumJobs_le (h := fun _ _ => 0) fun x i h => ?_) (Nat.le_of_eq (sum_zero _))
        split
        · rename_i v
          have := placed g h (by rw [v.1]; exact zero l hl)
          rw [v.1] at this
          simp [this.1, this.2.2] at k
        · omega
    have size : live.length + c.remove ≤ c.online.length := by
      have := count_hosts g (hs := live.map Limit.host)
        ((List.filter_sublist.map _).nodup nd) (by
          intro h m
          simp only [live, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at m
          obtain ⟨l, k, rfl⟩ := m
          exact k.2)
      simpa using this
    have cap : (live.map fun l => most c l).sum ≤ live.length * t + (live.map fun l => most c l - t).sum := by
      clear size bound
      induction live with
      | nil => simp
      | cons l ls ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
        omega
    have extra : (live.map fun l => most c l - t).sum ≤ (rs.map fun l => most c l - t).sum :=
      sum_filter_le rs _ _
    have wide := Nat.mul_le_mul_right t (show live.length ≤ c.online.length - c.remove by omega)
    have all := Nat.le_trans give (Nat.le_trans bound (Nat.le_trans cap (Nat.add_le_add wide extra)))
    simp only [Bool.and_eq_true] at all
    exact Nat.not_lt_of_ge all e

theorem closed_sound (g : Good c f ret) (ks : List Nat) : reason c q (.closed ks) = false := by
  cases e : reason c q (.closed ks) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨nd, more⟩, bad⟩ := e
    have sub : ∀ h ∈ (ks.filterMap fun k => c.limits[k]?).map Limit.host, h ∈ ret := by
      intro h m
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp m
      have b := List.all_eq_true.mp bad l hl
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at b
      obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp hl
      refine Decidable.byContradiction fun n => ?_
      have w := within g (List.mem_of_getElem? hk)
      rw [load_plan l b.1 (.inr n)] at w
      omega
    have := List.Nodup.length_le_of_subset nd sub
    have r2 : ret.length = c.remove := g.2.1
    rw [List.length_map] at this
    omega

theorem group_sound (g : Good c f ret) (a : Agrees c q f) (k cap : Nat) : reason c q (.group k cap) = false := by
  cases e : reason c q (.group k cap) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at e
    have w := (g.2.2.2.2.2.2.2.2.1 (k, cap) e.1).1
    rw [moved, List.filter_filter, length_filter_sum, sum_plan] at w
    refine Nat.not_lt_of_ge (Nat.le_trans (sumJobs_le fun x i h => ?_) w) e.2
    split
    · rename_i t
      simp only [beq_iff_eq] at t
      have m := goes_moves g a h t.1
      simp [put, t.2, m]
    · omega

theorem inside_ok (g : Good c f ret) (a : Agrees c q f) {hs : List Nat} {x : VM} {i : Nat}
    (h : c.jobs[i]? = some x) (w : inside c q hs x i = true) : f i ∈ hs := by
  simp only [inside, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq,
    List.contains_iff_mem] at w
  rcases w with w | ⟨p, hp, r, m⟩
  · exact w.2 _ (option_ok g h)
  · have v := (a p hp).1
    rw [r] at v
    rwa [v]

theorem ofService_plan (k : Nat) : ofService (c.plan f ret) k =
    (c.jobs.zipIdx.filter fun p => p.1.service == k).map fun p => put f p.1 p.2 := by
  rw [ofService, plan_jobs, List.filter_map]
  rfl

theorem crowd_src (k : Nat) (hs : List Nat) :
    crowd (ofService (c.plan f ret) k) hs VM.src = crowd (ofService c k) hs VM.src := by
  simp only [crowd, ofService, List.filter_filter, length_filter_sum]
  rw [sum_plan, sum_jobs]
  rfl

theorem crowd_dst (k : Nat) (hs : List Nat) : crowd (ofService (c.plan f ret) k) hs VM.dst =
    sumJobs c fun x i => if hs.contains (f i) && x.service == k then 1 else 0 := by
  simp only [crowd, ofService, List.filter_filter, length_filter_sum]
  rw [sum_plan]
  rfl

theorem crowd_le {xs : List VM} {hs : List Nat} (h : ∀ x ∈ xs, x.dst ∈ hs → x.src ∈ hs) :
    crowd xs hs VM.dst ≤ crowd xs hs VM.src := by
  simp only [crowd, length_filter_sum]
  refine sum_map_le fun x hx => ?_
  have := h x hx
  by_cases a : x.dst ∈ hs <;> by_cases b : x.src ∈ hs <;> simp_all

/-- A domain that starts over its cap takes none in from outside. -/
theorem stays_inside (g : Good c f ret) {p : Spread} (hp : p ∈ c.spreads) {hs : List Nat} (hd : hs ∈ p.domains)
    (o : packed c p hs = true) {i : Nat} {x : VM} (h : c.jobs[i]? = some x) (k : x.service = p.service)
    (d : f i ∈ hs) : x.src ∈ hs := by
  have w := List.all_eq_true.mp (g.2.2.2.2.2.2.2.2.2.2 p hp) hs hd
  unfold settled at w
  rw [crowd_src, show ((c.plan f ret).noWorse && decide (p.cap < crowd (ofService c p.service) hs VM.src)) = true from o,
    ite_eq_left rfl, List.all_eq_true] at w
  have m : put f x i ∈ ofService (c.plan f ret) p.service := by
    refine List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, h]⟩, ?_⟩
    simp [put, k]
  have := w _ m
  simpa [put, d] using this

theorem spread_ok (g : Good c f ret) {p : Spread} (hp : p ∈ c.spreads) {hs : List Nat} (hd : hs ∈ p.domains) :
    (sumJobs c fun x i => if hs.contains (f i) && x.service == p.service then 1 else 0) ≤ crowdMost c p hs := by
  rw [← crowd_dst (ret := ret)]
  unfold crowdMost
  split
  · rename_i o
    rw [← crowd_src (f := f) (ret := ret)]
    refine crowd_le fun y hy d => ?_
    obtain ⟨hy, k⟩ := List.mem_filter.mp hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    rw [get_plan] at hi
    cases h : c.jobs[i]? with
    | none => simp [h] at hi
    | some x =>
      simp only [h, Option.map_some, Option.some.injEq] at hi
      subst hi
      exact stays_inside (x := x) g hp hd o h (by simpa [put] using k) d
  · rename_i o
    have w := List.all_eq_true.mp (g.2.2.2.2.2.2.2.2.2.2 p hp) hs hd
    unfold settled at w
    rw [crowd_src, show ((c.plan f ret).noWorse && decide (p.cap < crowd (ofService c p.service) hs VM.src)) = false
      from Bool.eq_false_iff.mpr o, ite_eq_right (by simp)] at w
    exact of_decide_eq_true w

theorem spread_sound (g : Good c f ret) (a : Agrees c q f) (k : Nat) (js : List Nat) :
    reason c q (.spread k js) = false := by
  cases e : reason c q (.spread k js) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i p hp
      have hp := List.mem_of_getElem? hp
      refine Nat.not_lt_of_ge ?_ (of_decide_eq_true e)
      have sub : ∀ hs ∈ js.filterMap fun j => p.domains[j]?, hs ∈ p.domains := by
        intro hs m
        obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp m
        exact List.mem_of_getElem? hj
      generalize js.filterMap (fun j => p.domains[j]?) = ds at sub
      refine Nat.le_trans ?_ (sum_map_le fun hs m => spread_ok g hp (sub hs m))
      unfold sumJobs
      rw [sum_swap ds c.jobs.zipIdx fun hs z => if hs.contains (f z.2) && z.1.service == p.service then 1 else 0]
      refine sumJobs_le (c := c) (g := fun x i =>
        if x.service == p.service && inside c q ds.flatten x i then 1 else 0) (h := fun x i => (ds.map fun hs =>
        if hs.contains (f i) && x.service == p.service then 1 else 0).sum) fun x i h => ?_
      split
      · rename_i w
        rw [Bool.and_eq_true] at w
        obtain ⟨hs, m, inn⟩ := List.mem_flatten.mp (inside_ok g a h w.2)
        refine Nat.le_trans ?_ (single_le (fun hs => if hs.contains (f i) && x.service == p.service then 1 else 0) m)
        simp [inn, w.1]
      · omega

theorem entry_sound (g : Good c f ret) (a : Agrees c q f) (k j : Nat) : reason c q (.entry k j) = false := by
  cases e : reason c q (.entry k j) with
  | false => rfl
  | true =>
    exfalso
    simp only [reason] at e
    split at e
    · contradiction
    · rename_i p hp
      split at e
      · contradiction
      · rename_i hs hd
        rw [Bool.and_eq_true, List.any_eq_true] at e
        obtain ⟨o, z, hz, e⟩ := e
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at e
        have h := List.mem_zipIdx_iff_getElem?.mp hz
        have := stays_inside g (List.mem_of_getElem? hp) (List.mem_of_getElem? hd) o h e.1.1 (inside_ok g a h e.2)
        have no := e.1.2
        simp [this] at no

theorem reason_sound (g : Good c f ret) (a : Agrees c q f) (r : Reason) : reason c q r = false := by
  cases r with
  | limit k => exact limit_sound g a k
  | apart k => exact apart_sound g a k
  | row k => exact row_sound g a k
  | pool k => exact pool_sound g a k
  | hosts hs => exact hosts_sound g a hs
  | closed ks => exact closed_sound g ks
  | moves t => exact moves_sound g a t
  | group k cap => exact group_sound g a k cap
  | room d t hs ends => exact room_sound g a d t hs ends
  | spread k js => exact spread_sound g a k js
  | entry k j => exact entry_sound g a k j

theorem fold_some {α β : Type} {step : β → α → Option β} {xs : List α} {s e : β}
    (h : xs.foldlM step s = some e) : ∀ x ∈ xs, ∃ a b, step a x = some b := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldlM_cons] at h
    cases k : step s y with
    | none => simp [k] at h
    | some b =>
      have h : ys.foldlM step b = some e := by simpa [k] using h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨s, b, k⟩
      · exact ih h x hx

theorem refute_sound {R : Type} {ends : Known → R → Bool} (g : Good c f ret)
    (sound : ∀ q r, Agrees c q f → ends q r = false) {n : Nat} {script rest : List (Item R)}
    (h : refute c ends n q script = some rest) (a : Agrees c q f) : False := by
  induction n generalizing q script rest with
  | zero => simp [refute] at h
  | succ n ih =>
    cases script with
    | nil => simp [refute] at h
    | cons item items =>
      cases item with
      | stop r => simp [refute, sound q r a] at h
      | branch v =>
        rw [refute] at h
        cases k : c.jobs[v]? with
        | none => simp [k] at h
        | some x =>
          simp only [k] at h
          obtain ⟨s, e, w⟩ := fold_some h (f v) (option_ok g k)
          refine ih w ?_
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨rfl, (List.getElem?_eq_some_iff.mp k).1⟩
          · exact a p hp

theorem closes_sound {R : Type} {ends : Known → R → Bool} (g : Good c f ret)
    (sound : ∀ q r, Agrees c q f → ends q r = false) {script : List (Item R)}
    (h : closes c ends script = true) : False := by
  unfold closes at h
  split at h
  · rename_i e
    exact refute_sound g sound e (by simp [Agrees])
  · contradiction

/-- An accepted script rules out every destination of every VM and every choice of retired hosts. -/
theorem no_plan {c : Case} {script : List (Item Reason)} (h : refuted c script = true) : NoPlan c :=
  fun _ _ g => closes_sound g (fun _ r a => reason_sound g a r) h

#print axioms no_plan
end Placement
