/-! From a snapshot to the cases a search has refuted. `Link` says that a plan
of the first case is one of the second, whatever units the two count in. -/
namespace Placement

/-- x' is the same VM as x. Dimension d of x is δ d of x', and a unit of x is b/a units of x' there. -/
structure Twin (a b δ : Nat → Nat) (used : Nat → Prop) (stuck : Bool) (goal : Nat) (x x' : VM) : Prop where
  src : x'.src = x.src
  cost : x'.cost = x.cost
  optional : x'.optional = x.optional
  pool : x'.pool = x.pool
  group : x'.group = x.group
  allowed : goal ≠ 0 → goal ∈ x.allowed → goal ∈ x'.allowed
  before : ∀ d, used d → x'.before.getD (δ d) 0 * b d = x.before.getD d 0 * a d
  after : goal ≠ 0 ∨ stuck = true → ∀ d, used d → x'.quantities.getD (δ d) 0 * b d ≤ x.quantities.getD d 0 * a d
  loner : x.pool = 0 → x'.before = x'.quantities
  service : x'.service = x.service

/-- The second case may allow more, and leaves soft limits and shares open. -/
structure Link (c c' : Case) (f : Nat → Nat) (a b δ : Nat → Nat) (stuck : Bool) : Prop where
  pos : ∀ d, 0 < a d ∧ 0 < b d
  online : c'.online = c.online
  remove : c'.remove = c.remove
  apart : c'.apart = c.apart
  noWorse : c'.noWorse = c.noWorse
  forbidden : c'.forbidden = c.forbidden
  spreads : c'.spreads = c.spreads
  size : c'.jobs.length = c.jobs.length
  twin : ∀ i x x', c.jobs[i]? = some x → c'.jobs[i]? = some x' → Twin a b δ (fun d => ∃ l ∈ c.limits, l.dim = d) stuck (f i) x x'
  limit : ∀ l' ∈ c'.limits, ∃ l ∈ c.limits, l'.host = l.host ∧ l'.dim = δ l.dim ∧ l'.physical = l.physical ∧
    (l'.stay = l.stay ∧ l'.last = l.last) ∧ l'.free = l.free ∧ (l.stay ≠ 0 → stuck = true) ∧
    (l'.cap * b l.dim = l.cap * a l.dim ∨ (start c' l' ≤ l'.cap ∧ l.cap * a l.dim ≤ l'.cap * b l.dim)) ∧
    (l'.selected = true → l.selected = true ∧ (c'.changedOnly = true → (∃ x ∈ c.jobs, x.src = l.host ∧ x.before ≠ x.quantities) ∨
      ∀ i x x', c.jobs[i]? = some x → c'.jobs[i]? = some x' →
      x.src = l.host → f i ≠ 0 → x.before = x.quantities → x'.before = x'.quantities))
  moves : ∀ k' ∈ c'.maxMoves, ∃ k ∈ c.maxMoves, k ≤ k'
  groups : ∀ p' ∈ c'.moveCaps, ∃ p ∈ c.moveCaps, p'.1 = p.1 ∧ p.2 ≤ p'.2
  pools : ∀ p' ∈ c'.pools, p'.share = .any ∧ ∃ p ∈ c.pools, p'.id = p.id ∧ p'.remove = p.remove
  changed : c'.changedOnly = c.changedOnly
  alone : stuck = true → ∀ x ∈ c.jobs, x.pool = 0
  known : ∀ p ∈ c.pools, ∃ p' ∈ c'.pools, p'.id = p.id
  service : ∀ l' ∈ c'.limits, l'.physical = false → ∀ x' ∈ c'.jobs, qty x' l' = initial x' l'

theorem sum_pair {α β : Type} (g : α → Nat → Nat) (h : β → Nat → Nat) : ∀ (xs : List α) (ys : List β) (n : Nat),
    ys.length = xs.length → (∀ i x y, xs[i]? = some x → ys[i]? = some y → h y (n+i) ≤ g x (n+i)) →
    ((ys.zipIdx n).map fun p => h p.1 p.2).sum ≤ ((xs.zipIdx n).map fun p => g p.1 p.2).sum
  | [], [], _, _, _ => Nat.le_refl _
  | [], _::_, _, e, _ => by simp at e
  | _::_, [], _, e, _ => by simp at e
  | x::xs, y::ys, n, e, le => by
    have t := sum_pair g h xs ys (n+1) (by simpa using e) fun i u v hu hv => by
      have := le (i+1) u v (by simpa using hu) (by simpa using hv)
      rwa [show n + 1 + i = n + (i + 1) by omega]
    have z := le 0 x y rfl rfl
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add z t

theorem getD_eq (xs : List Nat) (d : Nat) : xs[d]?.getD 0 = xs.getD d 0 := by simp [List.getD_eq_getElem?_getD]

section link
variable {c c' : Case} {f : Nat → Nat} {ret : List Nat} {a b δ : Nat → Nat} {stuck : Bool}

theorem Link.get (k : Link c c' f a b δ stuck) {i : Nat} {x' : VM} (h : c'.jobs[i]? = some x') :
    ∃ x, c.jobs[i]? = some x ∧ Twin a b δ (fun d => ∃ l ∈ c.limits, l.dim = d) stuck (f i) x x' := by
  have lt : i < c.jobs.length := by
    rw [← k.size]
    exact (List.getElem?_eq_some_iff.mp h).1
  exact ⟨_, List.getElem?_eq_getElem lt, k.twin i _ _ (List.getElem?_eq_getElem lt) h⟩

theorem Link.sum (k : Link c c' f a b δ stuck) {g h : VM → Nat → Nat} (m n : Nat)
    (le : ∀ (i : Nat) (x x' : VM), c.jobs[i]? = some x → c'.jobs[i]? = some x' → h x' i * n ≤ g x i * m) :
    sumJobs c' h * n ≤ sumJobs c g * m := by
  unfold sumJobs
  rw [Nat.mul_comm _ n, Nat.mul_comm _ m, ← sum_mul, ← sum_mul]
  refine sum_pair (fun x i => m * g x i) (fun x i => n * h x i) _ _ 0 k.size fun i x y hx hy => ?_
  have := le i x y hx hy
  rw [Nat.zero_add, Nat.mul_comm n, Nat.mul_comm m]
  exact this

theorem Link.count (k : Link c c' f a b δ stuck) {g h : VM → Nat → Nat}
    (e : ∀ (i : Nat) (x x' : VM), c.jobs[i]? = some x → c'.jobs[i]? = some x' → h x' i = g x i) :
    sumJobs c' h = sumJobs c g := by
  refine Nat.le_antisymm ?_ ?_
  · have := k.sum (g := g) (h := h) 1 1 fun i x x' p q => by rw [e i x x' p q]; exact Nat.le_refl _
    simpa using this
  · refine sum_pair h g c'.jobs c.jobs 0 k.size.symm fun i x' x p q => ?_
    rw [Nat.zero_add, e i x x' q p]
    exact Nat.le_refl _

theorem Link.start (k : Link c c' f a b δ stuck) {l l' : Limit} (hl : l ∈ c.limits) (h : l'.host = l.host) (d : l'.dim = δ l.dim)
    (s : l'.stay = l.stay) (r : l'.free = l.free) : start c' l' * b l.dim = start c l * a l.dim := by
  have e : ∀ (i : Nat) (x x' : VM), c.jobs[i]? = some x → c'.jobs[i]? = some x' →
      (if x'.src = l'.host then initial x' l' else 0) * b l.dim = (if x.src = l.host then initial x l else 0) * a l.dim := by
    intro i x x' hx hx'
    have t := k.twin i x x' hx hx'
    have q := t.before l.dim ⟨l, hl, rfl⟩
    rw [t.src, h]
    split
    · simp only [initial, getD_eq, d, s, r]
      rw [Nat.mul_right_comm, q, Nat.mul_right_comm]
    · simp
  unfold Placement.start
  rw [sum_jobs, sum_jobs]
  refine Nat.le_antisymm (k.sum _ _ fun i x x' p q => Nat.le_of_eq (e i x x' p q)) ?_
  unfold sumJobs
  rw [Nat.mul_comm _ (a _), Nat.mul_comm _ (b _), ← sum_mul, ← sum_mul]
  refine sum_pair (fun (x : VM) _ => b l.dim * if x.src = l'.host then initial x l' else 0)
    (fun (x : VM) _ => a l.dim * if x.src = l.host then initial x l else 0) c'.jobs c.jobs 0 k.size.symm fun i x' x p q => ?_
  have := e i x x' q p
  rw [Nat.mul_comm (a _), Nat.mul_comm (b _)]
  exact Nat.le_of_eq this.symm

theorem Link.load (k : Link c c' f a b δ stuck) {l l' : Limit} (hl : l ∈ c.limits) (h : l'.host = l.host) (d : l'.dim = δ l.dim)
    (s : l'.stay = l.stay) (r : l'.free = l.free) (z : l.host ≠ 0) (st : l.stay ≠ 0 → stuck = true) :
    load (c'.plan f ret) (direct (c'.plan f ret)) l' * b l.dim ≤ load (c.plan f ret) (direct (c.plan f ret)) l * a l.dim := by
  by_cases o : l.stay = 0 ∨ l.host ∉ ret
  · rw [load_direct l o, load_direct l' (by rwa [s, h]), Nat.add_mul, Nat.add_mul]
    refine Nat.add_le_add (k.sum _ _ fun i x x' hx hx' => ?_) (k.sum _ _ fun i x x' hx hx' => ?_)
    · have t := k.twin i x x' hx hx'
      rw [h]
      split
      · rename_i e
        have := t.after (.inl (by rw [e]; exact z)) l.dim ⟨l, hl, rfl⟩
        simp only [qty, held, getD_eq, d, s, r]
        rw [Nat.mul_right_comm, Nat.mul_right_comm _ _ (a _)]
        exact Nat.mul_le_mul_right _ this
      · simp
    · have t := k.twin i x x' hx hx'
      rw [t.src, h]
      split
      · by_cases y : l.stay = 0
        · simp [keep, s, y]
        · have := t.after (.inr (st y)) l.dim ⟨l, hl, rfl⟩
          simp only [keep, held, getD_eq, d, s]
          rw [Nat.mul_right_comm, Nat.mul_right_comm _ _ (a _)]
          exact Nat.mul_le_mul_right _ this
      · simp
  · have o : l.stay ≠ 0 ∧ l.host ∈ ret := by simpa [not_or] using o
    have : Placement.load (c'.plan f ret) (direct (c'.plan f ret)) l' = 0 := by
      unfold Placement.load
      rw [ite_eq_left]
      simpa [Case.plan, h, s] using o
    rw [this, Nat.zero_mul]
    exact Nat.zero_le _

theorem Link.moved (k : Link c c' f a b δ stuck) (p p' : VM → Bool)
    (e : ∀ (i : Nat) (x x' : VM), c.jobs[i]? = some x → c'.jobs[i]? = some x' → p' (put f x' i) = p (put f x i)) :
    ((c'.plan f ret).jobs.filter p').length = ((c.plan f ret).jobs.filter p).length := by
  rw [length_filter_sum, length_filter_sum, sum_plan, sum_plan]
  exact k.count fun i x x' hx hx' => by rw [e i x x' hx hx']

theorem Link.cost (k : Link c c' f a b δ stuck) :
    ((Placement.moved (c'.plan f ret)).map VM.cost).sum = ((Placement.moved (c.plan f ret)).map VM.cost).sum := by
  simp only [Placement.moved, sum_filter, sum_plan]
  refine k.count fun i x x' hx hx' => ?_
  have t := k.twin i x x' hx hx'
  simp [put, t.src, t.cost]

theorem Link.dst (k : Link c c' f a b δ stuck) (i : Nat) :
    (c'.plan f ret).jobs[i]?.map VM.dst = (c.plan f ret).jobs[i]?.map VM.dst := by
  rw [get_plan, get_plan]
  cases h : c'.jobs[i]? with
  | none =>
    have : c.jobs[i]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢
      rwa [← k.size]
    simp [this]
  | some x' =>
    obtain ⟨x, hx, _⟩ := k.get h
    simp [hx, put]

theorem Link.src (k : Link c c' f a b δ stuck) (i : Nat) :
    (c'.plan f ret).jobs[i]?.map VM.src = (c.plan f ret).jobs[i]?.map VM.src := by
  rw [get_plan, get_plan]
  cases h : c'.jobs[i]? with
  | none =>
    have : c.jobs[i]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢
      rwa [← k.size]
    simp [this]
  | some x' =>
    obtain ⟨x, hx, t⟩ := k.get h
    simp [hx, put, t.src]

/-- What domain caps read of a VM. -/
def spot3 (x : VM) : Nat × Nat × Nat := (x.service, x.src, x.dst)

theorem Link.spots (k : Link c c' f a b δ stuck) :
    (c'.plan f ret).jobs.map spot3 = (c.plan f ret).jobs.map spot3 := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map, List.getElem?_map, get_plan, get_plan]
  cases h : c'.jobs[i]? with
  | none =>
    have : c.jobs[i]? = none := by
      rw [List.getElem?_eq_none_iff] at h ⊢
      rwa [← k.size]
    simp [this]
  | some x' =>
    obtain ⟨x, hx, t⟩ := k.get h
    simp [hx, put, spot3, t.src, t.service]

theorem crowd_spots (d : Case) (k : Nat) (hs : List Nat) : crowd (ofService d k) hs VM.src =
    ((d.jobs.map spot3).filter fun t => hs.contains t.2.1 && t.1 == k).length := by
  simp only [crowd, ofService, List.filter_filter, List.filter_map, Function.comp_def, spot3, List.length_map]

theorem spread_spots (d : Case) (p : Spread) : spreadOK d p = p.domains.all fun hs =>
    if d.noWorse && decide (p.cap < ((d.jobs.map spot3).filter fun t => hs.contains t.2.1 && t.1 == p.service).length) then
      (d.jobs.map spot3).all fun t => !(t.1 == p.service) || (!hs.contains t.2.2 || hs.contains t.2.1)
    else decide (((d.jobs.map spot3).filter fun t => hs.contains t.2.2 && t.1 == p.service).length ≤ p.cap) := by
  unfold spreadOK
  refine congrArg p.domains.all (funext fun hs => ?_)
  unfold settled
  rw [crowd_spots]
  congr 1
  · simp only [ofService, List.all_filter, List.all_map, Function.comp_def, spot3]
  · simp only [crowd, ofService, List.filter_filter, List.filter_map, Function.comp_def, spot3, List.length_map]

theorem valid_put {x : VM} {i : Nat} : validJob (c.plan f ret) (put f x i) = true ↔
    (x.optional = true → x.src = 0 ∧ x.pool = 0) ∧
    (f i = 0 → x.optional = true ∨ (x.pool ≠ 0 ∧ x.src ≠ 0)) ∧
    (f i ≠ 0 → f i ∈ c.online ∧ f i ∈ x.allowed ∧ f i ∉ ret) ∧
    (x.pool = 0 → x.before = x.quantities) ∧ (x.pool ≠ 0 → ∃ p ∈ c.pools, p.id = x.pool) := by
  by_cases h : f i = 0 <;> by_cases p : x.pool = 0 <;> cases o : x.optional <;>
    simp [validJob, put, Case.plan, okHost, h, p, o, and_assoc]

theorem filterMap_pair {α β γ : Type} (F : α × Nat → Option γ) (G : β × Nat → Option γ) :
    ∀ (xs : List α) (ys : List β) (n : Nat), ys.length = xs.length →
    (∀ i x y, xs[i]? = some x → ys[i]? = some y → G (y, n+i) = F (x, n+i)) →
    (ys.zipIdx n).filterMap G = (xs.zipIdx n).filterMap F
  | [], [], _, _, _ => rfl
  | [], _::_, _, e, _ => by simp at e
  | _::_, [], _, e, _ => by simp at e
  | x::xs, y::ys, n, e, h => by
    have t := filterMap_pair F G xs ys (n+1) (by simpa using e) fun i u v hu hv => by
      have := h (i+1) u v (by simpa using hu) (by simpa using hv)
      rwa [show n + 1 + i = n + (i + 1) by omega]
    have z := h 0 x y rfl rfl
    rw [List.zipIdx_cons, List.zipIdx_cons, List.filterMap_cons, List.filterMap_cons, t]
    rw [show n + 0 = n from rfl] at z
    rw [z]

theorem Link.log (k : Link c c' f a b δ stuck) : (direct (c'.plan f ret)).log = (direct (c.plan f ret)).log := by
  refine filterMap_pair _ _ _ _ 0 (by simp [plan_jobs, k.size]) fun i x x' hx hx' => ?_
  have s := k.src (ret := ret) i
  have d := k.dst (ret := ret) i
  rw [hx, hx'] at s d
  simp only [Option.map_some, Option.some.injEq] at s d
  simp only [s, d]

theorem cross {x y x' y' m n : Nat} (n0 : 0 < n) (hx : x' * n ≤ x * m) (hy : y * m ≤ y' * n) (h : x ≤ y) : x' ≤ y' :=
  Nat.le_of_mul_le_mul_right (Nat.le_trans hx (Nat.le_trans (Nat.mul_le_mul_right m h) hy)) n0

/-- A plan that fits the first case fits the second. -/
theorem Link.good (k : Link c c' f a b δ stuck) (g : Good c f ret) (z : ∀ l ∈ c.limits, l.host ≠ 0) : Good c' f ret := by
  have ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := g
  have mv : (Placement.moved (c'.plan f ret)).length = (Placement.moved (c.plan f ret)).length :=
    k.moved _ _ fun i x x' hx hx' => by simp [put, (k.twin i x x' hx hx').src]
  have dst : (c'.plan f ret).jobs.map VM.dst = (c.plan f ret).jobs.map VM.dst :=
    List.ext_getElem? fun i => by simpa using k.dst i
  have src : (c'.plan f ret).jobs.map VM.src = (c.plan f ret).jobs.map VM.src :=
    List.ext_getElem? fun i => by simpa using k.src i
  refine ⟨g1, g2.trans k.remove.symm, fun h m => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show h ∈ c'.online
    rw [k.online]; exact g3 h m
  · intro y hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    rw [get_plan] at hi
    cases hx' : c'.jobs[i]? with
    | none => simp [hx'] at hi
    | some x' =>
      obtain ⟨x, hx, t⟩ := k.get hx'
      simp only [hx', Option.map_some, Option.some.injEq] at hi
      subst hi
      have j := valid_put.mp (job_ok g hx)
      refine valid_put.mpr ?_
      rw [t.optional, t.src, t.pool, k.online]
      refine ⟨j.1, j.2.1, fun e => ?_, t.loner, fun e => ?_⟩
      · have := j.2.2.1 e
        exact ⟨this.1, t.allowed e this.2.1, this.2.2⟩
      · obtain ⟨p, hp, e⟩ := j.2.2.2.2 e
        obtain ⟨p', hp', e'⟩ := k.known p hp
        exact ⟨p', hp', e'.trans e⟩
  · intro p' hp'
    obtain ⟨any, p, hp, e1, e2⟩ := k.pools p' hp'
    have w := g5 p hp
    have n1 := k.moved (ret := ret) (fun x => x.pool == p.id) (fun x => x.pool == p'.id)
      fun i x x' hx hx' => by simp [put, (k.twin i x x' hx hx').pool, e1]
    have n2 := k.moved (ret := ret) (fun x => x.dst != 0 && x.pool == p.id) (fun x => x.dst != 0 && x.pool == p'.id)
      fun i x x' hx hx' => by simp [put, (k.twin i x x' hx hx').pool, e1]
    simp only [poolOK, any, List.filter_filter] at w ⊢
    rw [n1, n2, e1, e2]
    simp only [Bool.and_eq_true] at w ⊢
    refine ⟨w.1, List.all_eq_true.mpr fun l' hl' => ?_⟩
    split
    · rfl
    · rename_i ph
      refine List.all_eq_true.mpr fun y hy => ?_
      have hy := (List.mem_filter.mp hy).1
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      have := k.service l' hl' (by simpa using ph) q.1 (List.mem_iff_getElem?.mpr ⟨q.2, List.mem_zipIdx_iff_getElem?.mp hq⟩)
      simpa [put, qty, held, initial] using this
  · intro p hp
    have w := g6 p (by rw [show (c.plan f ret).apart = c'.apart from k.apart.symm]; exact hp)
    simp only [separated] at w ⊢
    rw [dst, src, show (c'.plan f ret).noWorse = (c.plan f ret).noWorse from k.noWorse]
    exact w
  · intro l' hl'
    obtain ⟨l, hl, h1, h2, h3, ⟨h4, la⟩, h5, st, cap, _⟩ := k.limit l' hl'
    have ⟨a0, b0⟩ := k.pos l.dim
    have ld := k.load (ret := ret) hl h1 h2 h4 h5 (z l hl) st
    have stt := k.start hl h1 h2 h4 h5
    have w := g7 l hl
    unfold Within over at w ⊢
    rw [start_plan] at w ⊢
    rw [show (c'.plan f ret).noWorse = (c.plan f ret).noWorse from k.noWorse, h3, la]
    have top : l.cap * a l.dim ≤ l'.cap * b l.dim := cap.elim (fun e => Nat.le_of_eq e.symm) (·.2)
    rcases cap with cap | cap
    · have lt : (l'.cap < Placement.start c' l') ↔ l.cap < Placement.start c l := by
        constructor
        · intro h
          refine Nat.lt_of_mul_lt_mul_right (a := a l.dim) ?_
          rw [← cap, ← stt]
          exact Nat.mul_lt_mul_of_pos_right h b0
        · intro h
          refine Nat.lt_of_mul_lt_mul_right (a := b l.dim) ?_
          rw [cap, stt]
          exact Nat.mul_lt_mul_of_pos_right h a0
      have zero : (l'.cap != 0) = (l.cap != 0) := by
        by_cases u : l.cap = 0
        · rw [u, Nat.zero_mul] at cap
          have : l'.cap = 0 := (Nat.mul_eq_zero.mp cap).resolve_right (by omega)
          simp [u, this]
        · by_cases v : l'.cap = 0
          · rw [v, Nat.zero_mul] at cap
            exact absurd ((Nat.mul_eq_zero.mp cap.symm).resolve_right (by omega)) u
          · rw [bne_iff_ne.mpr u, bne_iff_ne.mpr v]
      rw [zero]
      rw [show decide (l'.cap < Placement.start c' l') = decide (l.cap < Placement.start c l) from decide_eq_decide.mpr lt]
      split at w
      · rename_i e
        rw [ite_eq_left e]
        refine ⟨cross b0 ld (Nat.le_of_eq stt.symm) w.1, fun y hy yd pos => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
        obtain ⟨x, hx, t⟩ := k.get (List.mem_zipIdx_iff_getElem?.mp hq)
        have yd : f q.2 = l.host := by rw [← h1]; exact yd
        have af := t.after (.inl (by rw [yd]; exact z l hl)) l.dim ⟨l, hl, rfl⟩
        have := w.2 (put f x q.2) (List.mem_iff_getElem?.mpr ⟨q.2, by simp [get_plan, hx]⟩) yd (by
          have pos : 0 < q.1.quantities.getD (δ l.dim) 0 * (l.stay + l.free) := by
            simpa only [qty, held, put, getD_eq, h2, h4, h5] using pos
          simp only [qty, held, put, getD_eq]
          have p1 := Nat.pos_of_mul_pos_right pos
          have p2 := Nat.pos_of_mul_pos_left pos
          refine Nat.mul_pos (Nat.pos_of_ne_zero fun e => ?_) p2
          rw [e, Nat.zero_mul] at af
          have := Nat.mul_pos p1 b0
          omega)
        show q.1.src = l'.host
        rw [t.src, h1]; exact this
      · rename_i e
        rw [ite_eq_right e]
        exact cross b0 ld top w
    · have no : ¬ l'.cap < Placement.start c' l' := by omega
      simp only [no, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      split at w
      · refine cross (y := Placement.start c l) b0 ld ?_ w.1
        rw [← stt]
        exact Nat.mul_le_mul_right _ cap.1
      · exact cross b0 ld top w
  · intro n hn
    obtain ⟨m, hm, le⟩ := k.moves n (by simpa [Case.plan] using hn)
    have := g8 m (by simpa [Case.plan] using hm)
    have e : (direct (c'.plan f ret)).moves = (direct (c.plan f ret)).moves := mv
    omega
  · intro p' hp'
    obtain ⟨p, hp, e, le⟩ := k.groups p' hp'
    have w := g9 p hp
    unfold GroupOK at w ⊢
    rw [k.log]
    have n1 := k.moved (ret := ret) (fun x => x.group == p.1 && (x.src != 0 && x.dst != 0 && x.src != x.dst))
      (fun x => x.group == p'.1 && (x.src != 0 && x.dst != 0 && x.src != x.dst))
      fun i x x' hx hx' => by
        have t := k.twin i x x' hx hx'
        simp [put, t.group, t.src, e]
    have n2 : inGroup (c'.plan f ret) p'.1 = inGroup (c.plan f ret) p.1 := by
      funext v
      unfold inGroup
      rw [get_plan, get_plan, e]
      cases hx' : c'.jobs[v]? with
      | none =>
        have : c.jobs[v]? = none := by
          rw [List.getElem?_eq_none_iff] at hx' ⊢
          rwa [← k.size]
        simp [this]
      | some x' =>
        obtain ⟨x, hx, t⟩ := k.get hx'
        simp [hx, put, t.group]
    simp only [Placement.moved, List.filter_filter] at w ⊢
    rw [n1, n2]
    omega
  · intro row hr
    obtain ⟨p, hp, ne⟩ := g10 row (by rw [show (c.plan f ret).forbidden = c'.forbidden from k.forbidden.symm]; exact hr)
    exact ⟨p, hp, by rw [k.dst]; exact ne⟩
  · intro p hp
    have w := g11 p (by rw [show (c.plan f ret).spreads = c'.spreads from k.spreads.symm]; exact hp)
    rw [spread_spots] at w ⊢
    rw [k.spots, show (c'.plan f ret).noWorse = (c.plan f ret).noWorse from k.noWorse]
    exact w

theorem live_plan {c c' : Case} {s : State} {l l' : Limit} {m n : Nat} (size : c'.jobs.length = c.jobs.length)
    (h : l'.host = l.host) (st : l'.stay = l.stay) (fr : l'.free = l.free)
    (e : ∀ (i : Nat) (x x' : VM), c.jobs[i]? = some x → c'.jobs[i]? = some x' → held x' l' * n = held x l * m) :
    live c' s l' * n = live c s l * m := by
  have pair (i : Nat) : (c.jobs[i]? = none ∧ c'.jobs[i]? = none) ∨ ∃ x x', c.jobs[i]? = some x ∧ c'.jobs[i]? = some x' ∧
      held x' l' * n = held x l * m := by
    cases hx : c.jobs[i]? with
    | none => exact .inl ⟨rfl, by rw [List.getElem?_eq_none_iff] at hx ⊢; rwa [size]⟩
    | some x =>
      have lt := (List.getElem?_eq_some_iff.mp hx).1
      have hx' : c'.jobs[i]? = some (c'.jobs[i]'(by omega)) := List.getElem?_eq_getElem _
      exact .inr ⟨x, _, rfl, hx', e i x _ hx hx'⟩
  unfold live
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm _ n, Nat.mul_comm _ m, Nat.mul_comm _ n, Nat.mul_comm _ m,
    ← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul]
  congr 2
  · apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, List.zip, List.getElem?_zipWith]
    rcases pair i with ⟨h1, h2⟩ | ⟨x, x', h1, h2, q⟩
    · simp [h1, h2]
    · cases s.loc[i]? with
      | none => simp [h1, h2]
      | some a =>
        simp only [h1, h2, Option.map_some, h]
        congr 1
        split
        · simp only [qty, st, fr]
          rw [← Nat.mul_assoc, Nat.mul_comm n, q, ← Nat.mul_assoc, Nat.mul_comm m]
        · rfl
  · apply List.map_congr_left
    intro p _
    rcases pair p.1 with ⟨h1, h2⟩ | ⟨x, x', h1, h2, q⟩
    · simp [h1, h2]
    · simp only [h1, h2, Option.map_some, Option.getD_some, h]
      split
      · simp only [keep, st]
        rw [← Nat.mul_assoc, Nat.mul_comm n, q, ← Nat.mul_assoc, Nat.mul_comm m]
      · rfl

theorem Link.exact (k : Link c c' f a b δ stuck) (g : Good c f ret) (st : stuck = true) {i : Nat} {x x' : VM}
    (hx : c.jobs[i]? = some x) (hx' : c'.jobs[i]? = some x') {l : Limit} (hl : l ∈ c.limits) :
    x'.quantities.getD (δ l.dim) 0 * b l.dim = x.quantities.getD l.dim 0 * a l.dim := by
  have t := k.twin i x x' hx hx'
  have p := k.alone st x (List.mem_of_getElem? hx)
  rw [← t.loner p, ← (valid_put.mp (job_ok g hx)).2.2.2.1 p]
  exact t.before l.dim ⟨l, hl, rfl⟩

/-- When no pool shrinks, loads agree in every state. -/
theorem Link.live (k : Link c c' f a b δ stuck) (g : Good c f ret) (st : stuck = true) (s : State) {l l' : Limit}
    (hl : l ∈ c.limits) (h : l'.host = l.host) (d : l'.dim = δ l.dim) (e1 : l'.stay = l.stay) (e2 : l'.free = l.free) :
    live (c'.plan f ret) s l' * b l.dim = live (c.plan f ret) s l * a l.dim := by
  refine live_plan (by simp [plan_jobs, k.size]) h e1 e2 fun i x x' hx hx' => ?_
  rw [get_plan] at hx hx'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.mp hx'
  simp only [held, put, getD_eq, d]
  exact k.exact g st hy hy' hl

theorem Link.state (k : Link c c' f a b δ stuck) : direct (c'.plan f ret) = direct (c.plan f ret) := by
  have dst : (c'.plan f ret).jobs.map VM.dst = (c.plan f ret).jobs.map VM.dst := by
    apply List.ext_getElem?; intro i; rw [List.getElem?_map, List.getElem?_map]; exact k.dst i
  have mv : (Placement.moved (c'.plan f ret)).length = (Placement.moved (c.plan f ret)).length :=
    k.moved _ _ fun i x x' hx hx' => by simp [put, (k.twin i x x' hx hx').src]
  have left : (direct (c'.plan f ret)).left = (direct (c.plan f ret)).left := by
    refine filterMap_pair _ _ _ _ 0 (by simp [plan_jobs, k.size]) fun i x x' hx hx' => ?_
    have s := k.src (ret := ret) i
    have d := k.dst (ret := ret) i
    rw [hx, hx'] at s d
    simp only [Option.map_some, Option.some.injEq] at s d
    simp only [s, d]
  have log := k.log (ret := ret)
  have cost := k.cost (ret := ret)
  simp only [direct] at left log ⊢
  rw [dst, mv, cost, left, log]

theorem Link.measured (k : Link c c' f a b δ stuck) (g : Good c f ret) (z : ∀ l ∈ c.limits, l.host ≠ 0) {l l' : Limit}
    (hl : l ∈ c.limits) (h : l'.host = l.host) (sel : l'.selected = true → l.selected = true ∧ (c'.changedOnly = true → (∃ x ∈ c.jobs, x.src = l.host ∧ x.before ≠ x.quantities) ∨
      ∀ i x x', c.jobs[i]? = some x → c'.jobs[i]? = some x' →
      x.src = l.host → f i ≠ 0 → x.before = x.quantities → x'.before = x'.quantities))
    (m : measured (c'.plan f ret) (direct (c'.plan f ret)) l' = true) :
    measured (c.plan f ret) (direct (c.plan f ret)) l = true := by
  unfold Placement.measured at m ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at m ⊢
  obtain ⟨sel, fair⟩ := sel m.1
  refine ⟨sel, ?_⟩
  by_cases ch : c'.changedOnly = false
  · exact .inl (.inl (by rw [show (c.plan f ret).changedOnly = c'.changedOnly from k.changed.symm, ch]; rfl))
  rcases fair (by simpa using ch) with ⟨x, hx, h, ne⟩ | fair
  · refine .inl (.inr (List.any_eq_true.mpr ?_))
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨put f x i, List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, hi]⟩, by simp [put, h, ne]⟩
  rcases m.2 with (m | m) | m
  · exact absurd (show c'.changedOnly = false by simpa [Case.plan] using m) ch
  · refine .inl (.inr ?_)
    obtain ⟨y', hy', w⟩ := List.any_eq_true.mp m
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy'
    rw [get_plan] at hi
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.mp hi
    obtain ⟨x, hx, t⟩ := k.get hx'
    refine List.any_eq_true.mpr ⟨put f x i, List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, hx]⟩, ?_⟩
    simp only [put, t.src, h, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at w ⊢
    refine ⟨w.1, ?_⟩
    by_cases e : x.src = f i
    · refine .inr fun same => ?_
      have : f i ≠ 0 := by
        have := z l hl
        rcases w.1 with q | q <;> omega
      exact (w.2.resolve_left fun n => n e) (fair i x x' hx hx' (by rcases w.1 with q | q <;> omega) this same)
    · exact .inl e
  · refine .inr ?_
    obtain ⟨r', hr', w⟩ := List.any_eq_true.mp m
    obtain ⟨r, hr, e1, e2, _, ⟨e4, _⟩, e5, st, _⟩ := k.limit r' hr'
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at w ⊢
    refine ⟨⟨by rw [← e1, w.1.1, h], by rw [← e4]; exact w.1.2⟩, fun e => w.2 ?_⟩
    have b0 := (k.pos r.dim).2
    have st := st (by rw [← e4]; exact w.1.2)
    rw [start_plan] at e ⊢
    refine Nat.eq_of_mul_eq_mul_right b0 ?_
    rw [k.start hr e1 e2 e4 e5, ← e, k.state]
    unfold Placement.load
    rw [e4, e1, show (c'.plan f ret).retired = (c.plan f ret).retired from rfl]
    split
    · simp
    · exact k.live g st _ hr e1 e2 e4 e5
end link

/-- What one raise applies to. A service cap covers every host. -/
inductive Key where
  | capacity (host dim : Nat)
  | count (dim : Nat)
  | ending (host dim : Nat)
  | moves
  | group (g : Nat)
  deriving DecidableEq

def keyOf (l : Limit) : Key := if l.last then .ending l.host l.dim else if l.physical then .capacity l.host l.dim else .count l.dim

def Case.raise (c : Case) (up : Key → Nat) : Case :=
  { c with
    limits := c.limits.map fun l => { l with cap := l.cap + up (keyOf l) }
    maxMoves := c.maxMoves.map (· + up .moves)
    moveCaps := c.moveCaps.map fun p => (p.1, p.2 + up (.group p.1)) }

/-- A way of sharing pools, with the units and loads that go with it. -/
structure Half where
  units : Units
  way : Share
  q : List (Nat × List Nat)

/-- One case to search. With `gone` it speaks only of plans that remove exactly
those VMs. With `other` a plan has to fit under a second way of sharing too. -/
structure View extends Half where
  gone : Option (List Nat)
  other : Option Half

def View.shut (v : View) (i : Nat) : Bool := (v.gone.getD []).contains i

/-- The case for a view's first way of sharing, without soft limits and limits on moves, which depend on their order. -/
def View.lone (s : Snapshot) (v : View) : Case :=
  let c := s.case v.units v.way v.q
  { c with
    jobs := s.vms.zipIdx.map fun p => { s.job v.units v.q p.1 p.2 with allowed := if v.shut p.2 then [] else p.1.allowed }
    limits := c.limits.map fun l => { l with soft := none }
    pools := c.pools.map fun p => { p with share := .any }
    moveIn := [] }

def View.mate (v : View) (o : Half) : View := ⟨o, v.gone, none⟩

/-- Whether a limit of a may count toward the peak. If only changed hosts count,
a host has changed in a once a VM that starts there has a new load in a. Without
one, a VM there whose load differs in b alone would make the host count wrongly. -/
def Limit.fair (l : Limit) (a b : Case) : Bool :=
  l.selected && (!a.changedOnly || a.jobs.any (fun x => x.src == l.host && x.before != x.quantities) ||
    (a.jobs.zip b.jobs).all fun p =>
    p.1.src != l.host || p.1.before != p.1.quantities || p.2.before == p.2.quantities)

/-- One case for two ways of sharing. Resources of b follow the n dimensions of a. -/
def Case.join (n : Nat) (a b : Case) : Case :=
  { a with
    jobs := List.zipWith (fun x y => { x with before := x.before ++ y.before, quantities := x.quantities ++ y.quantities }) a.jobs b.jobs
    limits := (a.limits.map fun l => { l with selected := l.fair a b }) ++
      (b.limits.filter (·.physical)).map fun l => { l with dim := l.dim + n, selected := l.fair b a } }

def View.case (s : Snapshot) (v : View) : Case :=
  match v.other with
  | none => v.lone s
  | some o => (v.lone s).join (s.credit.length + s.caps.length) ((v.mate o).lone s)

/-- Load of a pool's members, leaving out those in g. -/
def Case.pooled (c : Case) (id d : Nat) (g : Nat → Bool) : Nat :=
  sumJobs c fun x i => if x.pool = id && !g i then x.before.getD d 0 else 0

/-- The quantities of pool members are what they must be, or for a proportional
split among unknown survivors, their own load, which the share never falls below. -/
def Case.shared (c : Case) (n : Nat) (gone : Option (List Nat)) : Bool :=
  c.pools.all fun p => (List.range n).all fun d =>
    let whole := c.pooled p.id d fun _ => false
    let size := sumJobs c fun x _ => if x.pool = p.id then 1 else 0
    let rest := c.pooled p.id d (gone.getD []).contains
    c.jobs.zipIdx.all fun (x, i) => x.pool != p.id || match p.share, gone with
      | .equal, _ => x.quantities.getD d 0 * (size - p.remove) == whole
      | .proportional, none => x.quantities.getD d 0 == x.before.getD d 0
      | .proportional, some g => g.contains i ||
        (x.quantities.getD d 0 * rest == x.before.getD d 0 * whole && (rest != 0 || x.quantities.getD d 0 == 0))
      | .any, _ => false

/-- Removing g leaves nobody to share by, which no proportional split allows. -/
def Case.barren (c : Case) (n : Nat) (g : List Nat) : Bool :=
  c.pools.any fun p => p.share == .proportional && (List.range n).any fun d =>
    c.pooled p.id d (fun _ => false) != 0 && c.pooled p.id d g.contains == 0

def pick {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (pick k xs).map (x :: ·) ++ pick (k+1) xs

/-- The VMs that p may remove. -/
def Snapshot.members (s : Snapshot) (p : Shrink) : List Nat :=
  (s.vms.zipIdx.filter fun x => x.1.service == p.service && x.1.src != 0).map (·.2)

/-- Every way to choose the VMs that leave. -/
def Snapshot.choices (s : Snapshot) : List (List Nat) :=
  s.pools.foldr (fun p rest => (pick p.remove (s.members p)).flatMap fun g => rest.map (g ++ ·)) [[]]

/-- Views that together speak of every plan. -/
structure Cover where
  units : Units
  views : List View

def Snapshot.covers (s : Snapshot) (cv : Cover) : Bool :=
  let n := s.credit.length
  let ok := fun (v : View) => s.ways.contains v.way && s.whole v.units v.q && (s.case v.units v.way v.q).shared n v.gone
  cv.views.all (fun v => ok v && match v.other with | none => true | some o => !s.pools.isEmpty && ok (v.mate o)) &&
  (cv.views.any (fun v => v.gone == none) || (s.whole cv.units [] && s.choices.all fun g =>
    cv.views.any (fun v => v.gone == some g) || s.ways.any fun w => (s.case cv.units w []).barren n g))

theorem mem_pick {α : Type} {ys xs : List α} (h : ys.Sublist xs) : ys ∈ pick ys.length xs := by
  induction h with
  | slnil => simp [pick]
  | cons x h ih =>
    rename_i ys xs
    cases ys with
    | nil => simp [pick]
    | cons y ys => simpa [pick] using Or.inr ih
  | cons_cons x h ih => simpa [pick] using Or.inl ih

section units
variable {s : Snapshot} {u : Units} {q : List (Nat × List Nat)}

theorem units_cross {x : Amount} {m n : Nat} (hm : x.whole m = true) (hn : x.whole n = true) :
    x.units m * n = x.units n * m := by
  simp only [Amount.whole, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hm hn
  obtain ⟨i, hi⟩ := Nat.dvd_of_mod_eq_zero hm.2
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hn.2
  have d : 0 < x.den := Nat.pos_of_ne_zero hm.1
  simp only [Amount.units]
  rw [hi, hj, Nat.mul_div_cancel_left _ d, Nat.mul_div_cancel_left _ d]
  simp only [Nat.mul_left_comm, Nat.mul_comm]

structure Whole (s : Snapshot) (u : Units) (q : List (Nat × List Nat)) : Prop where
  size : u.length = s.credit.length
  pos : ∀ d, 0 < u.of d
  capacity : ∀ xs ∈ s.capacity, xs.length = s.credit.length ∧ ∀ (d : Nat) (x : Amount), xs[d]? = some x → x.whole (u.of d) = true
  demand : ∀ v ∈ s.vms, v.demand.length = s.credit.length ∧
    ∀ (d : Nat) (x : Amount), v.demand[d]? = some x → x.whole (u.of d) = true
  credit : ∀ x ∈ s.credit, 0 < x.den ∧ x.num ≤ x.den ∧ (s.pools = [] ∨ x.num = x.den)
  ends : ∀ e ∈ s.ends, e.2.1 < s.credit.length ∧ e.2.2.whole (u.of e.2.1) = true
  nodup : (s.pools.map (·.service)).Nodup
  ways : ∀ p ∈ s.pools, p.ways ≠ [] ∧ Share.any ∉ p.ways
  given : ∀ p ∈ q, p.2.length = s.credit.length

theorem whole_iff (h : s.whole u q = true) : Whole s u q := by
  simp only [Snapshot.whole, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ends⟩, _⟩, h6⟩, h7⟩, h8⟩, _⟩, _⟩, h9⟩ := h
  refine ⟨h1, fun d => ?_, fun xs m => ⟨(h3 xs m).1, fun d x e => ?_⟩, fun v m => ⟨(h4 v m).1, fun d x e => ?_⟩,
    fun x m => ⟨(h6 x m).1.1, (h6 x m).1.2, (h6 x m).2⟩, ends, h7, fun p m => ⟨(h8 p m).1, by simpa using (h8 p m).2⟩, h9⟩
  · unfold Units.of
    rw [List.getD_eq_getElem?_getD]
    cases e : u[d]? with
    | none => simp
    | some y => simpa using h2 y (List.mem_of_getElem? e)
  · exact (h3 xs m).2 (x, d) (List.mem_zipIdx_iff_getElem?.mpr e)
  · exact (h4 v m).2 (x, d) (List.mem_zipIdx_iff_getElem?.mpr e)

theorem of_ge (w : Whole s u q) {d : Nat} (h : s.credit.length ≤ d) : u.of d = 1 := by
  unfold Units.of
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [w.size]; exact h)]
  rfl

theorem tally_get (xs : List Amount) (d : Nat) : (tally u xs)[d]? = xs[d]?.map fun x => x.units (u.of d) := by
  simp [tally, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]

def Snapshot.wants (s : Snapshot) (u : Units) (q : List (Nat × List Nat)) (r : Request) (i : Nat) : List Nat :=
  if spot (s.pools.map (·.service)) r.service == 0 then tally u r.demand else (q.lookup i).getD (tally u r.demand)

theorem lookup_mem {α : Type} {i : Nat} {xs : List (Nat × α)} {y : α} (h : xs.lookup i = some y) : (i, y) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    obtain ⟨j, z⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      have e : i = j := by simpa using e
      simp_all
    · exact List.mem_cons_of_mem _ (ih h)

theorem wants_length (w : Whole s u q) {r : Request} (m : r ∈ s.vms) (i : Nat) :
    (s.wants u q r i).length = s.credit.length := by
  have t : (tally u r.demand).length = s.credit.length := by simp [tally, (w.demand r m).1]
  unfold Snapshot.wants
  split
  · exact t
  · cases e : q.lookup i with
    | none => exact t
    | some y => exact w.given _ (lookup_mem e)

theorem quantities_eq (r : Request) (i : Nat) : (s.job u q r i).quantities =
    s.wants u q r i ++ s.caps.map fun p => if r.service == p.1 then 1 else 0 := rfl

theorem before_cross {u' : Units} {q' : List (Nat × List Nat)} (w : Whole s u q) (w' : Whole s u' q')
    {r : Request} (m : r ∈ s.vms) (i d : Nat) :
    (s.job u' q' r i).before.getD d 0 * u.of d = (s.job u q r i).before.getD d 0 * u'.of d := by
  have t : (tally u r.demand).length = s.credit.length := by simp [tally, (w.demand r m).1]
  have t' : (tally u' r.demand).length = s.credit.length := by simp [tally, (w.demand r m).1]
  simp only [Snapshot.job, List.getD_eq_getElem?_getD]
  by_cases h : d < s.credit.length
  · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), tally_get, tally_get]
    cases e : r.demand[d]? with
    | none => simp
    | some x => exact units_cross ((w'.demand r m).2 d x e) ((w.demand r m).2 d x e)
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), of_ge w (by omega),
      of_ge w' (by omega), t, t']

theorem sum_case (way : Share) (g : VM → Nat → Nat) :
    sumJobs (s.case u way q) g = (s.vms.zipIdx.map fun p => g (s.job u q p.1 p.2) p.2).sum := by
  have : (s.case u way q).jobs.zipIdx = s.vms.zipIdx.map fun p => (s.job u q p.1 p.2, p.2) := by
    apply List.ext_getElem?
    intro i
    simp [Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, Function.comp_def]
  rw [sumJobs, this, List.map_map]
  rfl

theorem pooled_cross {u' : Units} {q' : List (Nat × List Nat)} {way way' : Share} (w : Whole s u q) (w' : Whole s u' q')
    (id d : Nat) (g : Nat → Bool) :
    (s.case u' way' q').pooled id d g * u.of d = (s.case u way q).pooled id d g * u'.of d := by
  unfold Case.pooled
  rw [sum_case, sum_case, Nat.mul_comm, Nat.mul_comm _ (u'.of d), ← sum_mul, ← sum_mul]
  congr 1
  apply List.map_congr_left
  intro p hp
  have := before_cross w w' (List.fst_mem_of_mem_zipIdx hp) p.2 d
  rw [Nat.mul_comm, Nat.mul_comm (u'.of d)]
  simp only [show (s.job u' q' p.1 p.2).pool = (s.job u q p.1 p.2).pool from rfl]
  split
  · exact this
  · simp

/-- Every open host limits every resource. -/
theorem dim_limit (w : Whole s u q) {way : Share} {h d : Nat} (m : h ∈ s.online) (lt : d < s.credit.length) :
    ∃ l ∈ (s.case u way q).limits, l.dim = d ∧ l.physical = true ∧ 0 < l.stay + l.free := by
  have m' := m
  simp only [Snapshot.online, List.mem_filter, List.mem_map, List.mem_range] at m'
  obtain ⟨⟨k, hk, rfl⟩, _⟩ := m'
  have hx : s.capacity[k]? = some s.capacity[k] := List.getElem?_eq_getElem hk
  have len := (w.capacity _ (List.mem_of_getElem? hx)).1
  have hd : s.capacity[k][d]? = some (s.capacity[k][d]'(by omega)) := List.getElem?_eq_getElem (by omega)
  refine ⟨s.limit u (.amount (k+1) d (s.capacity[k][d]'(by omega))), List.mem_map.mpr ⟨_, ?_, rfl⟩, rfl, rfl, ?_⟩
  · refine List.mem_flatMap.mpr ⟨k+1, m, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(_, d), List.mem_zipIdx_iff_getElem?.mpr ?_, rfl⟩))⟩
    simp only [Nat.add_sub_cancel, hx, Option.getD_some]
    exact hd
  · have c := w.credit s.credit[d] (List.getElem_mem lt)
    simp only [Snapshot.limit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    omega
end units

section enter
variable {s : Snapshot} {u : Units} {q : List (Nat × List Nat)} {v : View} {f : Nat → Nat} {ret : List Nat}
  {up : Key → Nat}

theorem filter_plan {c : Case} (p : VM → Bool) (h : VM → Nat) : (((c.plan f ret).jobs.filter p).map h).sum =
    sumJobs c fun x i => if p (put f x i) then h (put f x i) else 0 := by
  rw [sum_filter, sum_plan]

theorem pooled_mul (c : Case) (id d : Nat) (g : Nat → Bool) (k : Nat) :
    c.pooled id d g * k = sumJobs c fun x i => if x.pool = id && !g i then x.before.getD d 0 * k else 0 := by
  unfold Case.pooled sumJobs
  rw [Nat.mul_comm, ← sum_mul]
  congr 1
  apply List.map_congr_left
  intro p _
  show k * (if _ then _ else _) = if _ then _ else _
  split
  · exact Nat.mul_comm _ _
  · rfl

theorem sum_raise (c : Case) (g : VM → Nat → Nat) : sumJobs (c.raise up) g = sumJobs c g := rfl

/-- Shares under the view are those of the plan, or no more than those. -/
theorem share_cross (w : Whole s u q) (wv : Whole s v.units v.q)
    (ok : (s.case v.units v.way v.q).shared s.credit.length v.gone = true)
    (g : Good ((s.case u v.way q).raise up) f ret)
    (m : ∀ g, v.gone = some g → ∀ (i : Nat) (r : Request), s.vms[i]? = some r →
      spot (s.pools.map (·.service)) r.service ≠ 0 → (i ∈ g ↔ f i = 0))
    {i : Nat} {r : Request} (hr : s.vms[i]? = some r) (inp : spot (s.pools.map (·.service)) r.service ≠ 0)
    (z : f i ≠ 0) {d : Nat} (lt : d < s.credit.length) :
    (s.job v.units v.q r i).quantities.getD d 0 * u.of d ≤ (s.job u q r i).quantities.getD d 0 * v.units.of d ∧
    ((s.job u q r i).before.getD d 0 = (s.job u q r i).quantities.getD d 0 →
      (s.job v.units v.q r i).before.getD d 0 = (s.job v.units v.q r i).quantities.getD d 0) := by
  let C := s.case u v.way q
  let D := s.case v.units v.way v.q
  have hx : (C.raise up).jobs[i]? = some (s.job u q r i) := by
    simp [C, Case.raise, Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, hr]
  have hy : D.jobs[i]? = some (s.job v.units v.q r i) := by
    simp [D, Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, hr]
  have pl := valid_put.mp (job_ok g hx)
  obtain ⟨p, hp, id⟩ := pl.2.2.2.2 inp
  obtain ⟨l0, hl0, dim, ph, pos⟩ := dim_limit (way := v.way) w (pl.2.2.1 z).1 lt
  have po := g.2.2.2.2.1 p hp
  simp only [poolOK, Bool.and_eq_true, List.all_eq_true] at po
  have po' := po.2 _ (List.mem_map.mpr ⟨l0, hl0, rfl⟩)
  rw [ite_eq_left (by simpa using ph)] at po'
  have ⟨a0, b0⟩ : 0 < v.units.of d ∧ 0 < u.of d := ⟨wv.pos d, w.pos d⟩
  let L : Limit := { l0 with cap := l0.cap + up (keyOf l0) }
  have pos : 0 < L.stay + L.free := pos
  have dim : L.dim = d := dim
  -- The sums that poolOK compares, as sums over all VMs.
  have kids : (((C.raise up).plan f ret).jobs.filter fun x => x.pool == p.id).length =
      sumJobs D fun x _ => if x.pool = p.id then 1 else 0 := by
    rw [length_filter_sum, sum_plan]
    rw [sum_raise, sum_case, sum_case]
    simp [put, Snapshot.job]
  have total : ((((C.raise up).plan f ret).jobs.filter fun x => x.pool == p.id).map fun x => initial x L).sum =
      C.pooled p.id d (fun _ => false) * (L.stay + L.free) := by
    rw [filter_plan, pooled_mul, sum_raise]
    simp [put, initial, dim, List.getD_eq_getElem?_getD]
  have inq : put f (s.job u q r i) i ∈ (((C.raise up).plan f ret).jobs.filter fun x => x.pool == p.id).filter
      fun x => x.dst != 0 := by
    simp only [List.mem_filter]
    refine ⟨⟨List.mem_iff_getElem?.mpr ⟨i, by simp [get_plan, hx]⟩, ?_⟩, by simpa [put] using z⟩
    simpa [put] using id.symm
  have cw := pooled_cross (way := v.way) (way' := v.way) w wv p.id d (fun _ => false)
  have cb := before_cross w wv (List.mem_of_getElem? hr) i d
  have ok := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) d (List.mem_range.mpr lt)
  have ok := List.all_eq_true.mp ok (s.job v.units v.q r i, i) (List.mem_zipIdx_iff_getElem?.mpr hy)
  have member : ((s.job v.units v.q r i).pool != p.id) = false := by
    have : (s.job v.units v.q r i).pool = p.id := id.symm
    simp [this]
  have ok := ((Bool.or_eq_true _ _).mp ok).resolve_left fun h => absurd (h.symm.trans member) (by simp)
  have ini : initial (put f (s.job u q r i) i) L = (s.job u q r i).before.getD d 0 * (L.stay + L.free) := by
    simp [put, initial, dim, List.getD_eq_getElem?_getD]
  have qt : qty (put f (s.job u q r i) i) L = (s.job u q r i).quantities.getD d 0 * (L.stay + L.free) := by
    simp [put, qty, held, dim, List.getD_eq_getElem?_getD]
  generalize bb : (s.job u q r i).before.getD d 0 = B at *
  generalize (s.job u q r i).quantities.getD d 0 = Q at *
  generalize (s.job v.units v.q r i).before.getD d 0 = B' at *
  generalize (s.job v.units v.q r i).quantities.getD d 0 = Q' at *
  suffices ex : Q' * u.of d = Q * v.units.of d ∨ (B ≤ Q ∧ Q' = B') by
    rcases ex with ex | ⟨le, rfl⟩
    · refine ⟨Nat.le_of_eq ex, fun e => ?_⟩
      rw [← e, ← cb] at ex
      exact (Nat.eq_of_mul_eq_mul_right b0 ex).symm
    · exact ⟨by rw [cb]; exact Nat.mul_le_mul_right _ le, fun _ => rfl⟩
  have below : B ≤ C.pooled p.id d fun _ => false := by
    have := single_le (fun p' : VM × Nat => if p'.1.pool = p.id && !false then p'.1.before.getD d 0 else 0)
      (show (s.job u q r i, i) ∈ C.jobs.zipIdx from List.mem_zipIdx_iff_getElem?.mpr hx)
    simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq] at this
    rw [ite_eq_left id.symm, bb] at this
    unfold Case.pooled sumJobs
    simpa only [Bool.not_false, Bool.and_true, decide_eq_true_eq] using this
  have kept := po.1.2
  generalize ks : ((((C.raise up).plan f ret).jobs.filter fun x => x.pool == p.id).filter
      fun x => x.dst != 0) = K at *
  rw [show (fun x : VM => initial x { l0 with cap := l0.cap + up (keyOf l0) }) = fun x => initial x L from rfl, total] at po'
  rw [kids] at kept
  have W0 : L.stay + L.free ≠ 0 := by omega
  cases share : p.share with
  | any => simp [share] at ok
  | equal =>
    simp only [share, beq_iff_eq] at ok po'
    have e := List.all_eq_true.mp po' _ inq
    simp only [beq_iff_eq] at e
    rw [show qty (put f (s.job u q r i) i) { l0 with cap := l0.cap + up (keyOf l0) } = _ from qt] at e
    have k0 : K.length ≠ 0 := by simpa using po.1.1.2
    have size : (sumJobs D fun x _ => if x.pool = p.id then 1 else 0) - p.remove = K.length := by
      simp only [beq_iff_eq] at kept
      omega
    rw [size] at ok
    have e : Q * K.length = C.pooled p.id d fun _ => false := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero W0) ?_
      rw [← e]; grind
    left
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero k0) ?_
    grind
  | proportional =>
    have rest : (K.map fun x => initial x L).sum =
        (sumJobs C fun x i => if x.pool = p.id && !(f i == 0) then x.before.getD d 0 else 0) * (L.stay + L.free) := by
      rw [← ks, List.filter_filter, filter_plan, sum_raise]
      have := pooled_mul C p.id d (fun i => f i == 0) (L.stay + L.free)
      unfold Case.pooled at this
      rw [this]
      unfold sumJobs
      congr 1
      apply List.map_congr_left
      intro y _
      by_cases a : f y.2 = 0 <;> by_cases b : y.1.pool = p.id <;>
        simp [put, a, b, initial, dim, List.getD_eq_getElem?_getD]
    simp only [share] at po'
    rw [show (fun x : VM => initial x { l0 with cap := l0.cap + up (keyOf l0) }) = fun x => initial x L from rfl, rest] at po'
    generalize rs : (sumJobs C fun x i => if x.pool = p.id && !(f i == 0) then x.before.getD d 0 else 0) = R at *
    simp only [Bool.and_eq_true, Bool.or_eq_true] at po'
    have e := List.all_eq_true.mp po'.2 _ inq
    have full := po'.1
    simp only [beq_iff_eq, bne_iff_ne] at e full
    rw [show qty (put f (s.job u q r i) i) { l0 with cap := l0.cap + up (keyOf l0) } = _ from qt,
      show initial (put f (s.job u q r i) i) { l0 with cap := l0.cap + up (keyOf l0) } = _ from ini] at e
    have le : R ≤ C.pooled p.id d fun _ => false := by
      rw [← rs]
      refine sumJobs_le fun x j _ => ?_
      by_cases a : f j = 0 <;> by_cases b : x.pool = p.id <;> simp [a, b]
    generalize C.pooled p.id d (fun _ => false) = T at *
    have e : Q * R = B * T := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pos_of_ne_zero W0) (Nat.pos_of_ne_zero W0)) ?_
      grind
    have full : T = 0 ∨ R ≠ 0 := by
      rcases full with h | h
      · exact .inl ((Nat.mul_eq_zero.mp h).resolve_right W0)
      · exact .inr fun a => h (by rw [a, Nat.zero_mul])
    cases how : v.gone with
    | none =>
      simp only [share, how, beq_iff_eq] at ok
      refine .inr ⟨?_, ok⟩
      rcases Nat.eq_zero_or_pos R with h | h
      · have := full.resolve_right (by simp [h]); omega
      · refine Nat.le_of_mul_le_mul_right ?_ h
        rw [e]; exact Nat.mul_le_mul_left _ le
    | some gs =>
      have mem := m gs how
      have not : gs.contains i = false := by simpa using fun h => z ((mem i r hr inp).mp h)
      simp only [share, how, not, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        Option.getD_some] at ok
      have rr : C.pooled p.id d gs.contains = R := by
        rw [← rs]
        unfold Case.pooled
        rw [sum_case, sum_case]
        congr 1
        apply List.map_congr_left
        intro y hy
        by_cases b : (s.job u q y.1 y.2).pool = p.id
        · have := mem y.2 y.1 (List.mem_zipIdx_iff_getElem?.mp hy) (by
            have : (s.job u q y.1 y.2).pool ≠ 0 := by rw [b, id]; exact inp
            exact this)
          by_cases a : f y.2 = 0 <;> simp_all
        · simp [b]
      have cr := pooled_cross (way := v.way) (way' := v.way) w wv p.id d gs.contains
      rw [rr] at cr
      generalize (s.case v.units v.way v.q).pooled p.id d gs.contains = R' at *
      generalize (s.case v.units v.way v.q).pooled p.id d (fun _ => false) = T' at *
      rcases Nat.eq_zero_or_pos R with h | h
      · have t0 := full.resolve_right (by simp [h])
        have b0' : B = 0 := by omega
        have r0 : R' = 0 := by
          rw [h, Nat.zero_mul] at cr
          exact (Nat.mul_eq_zero.mp cr).resolve_right (by omega)
        have q0 := ok.2.resolve_left (by simp [r0])
        have : B' = 0 := by
          rw [b0', Nat.zero_mul] at cb
          exact (Nat.mul_eq_zero.mp cb).resolve_right (by omega)
        exact .inr ⟨by omega, by omega⟩
      · left
        refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos h a0) ?_
        have : Q' * u.of d * (R * v.units.of d) = (Q' * R') * (u.of d * u.of d) := by grind
        rw [this, ok.1]
        have : Q * v.units.of d * (R * v.units.of d) = (Q * R) * (v.units.of d * v.units.of d) := by grind
        rw [this, e]
        grind

/-- A raise in the units of the plan's case, large enough in those of the view. -/
def Case.lift (c : Case) (units : Units) (up : Key → Nat) (k : Key) : Nat :=
  if up k = 0 then 0 else up k * (match k with | .capacity _ d | .ending _ d => units.of d | _ => 1) + (c.limits.map (start c)).sum

theorem job_get {way : Share} {i : Nat} {x : VM} (h : (s.case u way q).jobs[i]? = some x) :
    ∃ r, s.vms[i]? = some r ∧ x = s.job u q r i := by
  simp only [Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr, by simpa using e.symm⟩

theorem lift_le (c : Case) (units : Units) (up : Key → Nat) (k : Key)
    (h : (match k with | .capacity _ d | .ending _ d => units.of d | _ => 1) = 1) : up k ≤ c.lift units up k := by
  unfold Case.lift
  split
  · omega
  · rw [h]; omega

theorem row_dim {h d cap : Nat} (m : Row.count h d cap ∈ s.rows) : s.credit.length ≤ d := by
  simp only [Snapshot.rows, List.mem_flatMap, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
    false_or, or_false, Row.count.injEq] at m
  obtain ⟨_, _, _, _, _, rfl, _⟩ := m
  omega

theorem row_end {h d : Nat} {cap : Amount} (m : Row.ending h d cap ∈ s.rows) : (h, d, cap) ∈ s.ends := by
  simp only [Snapshot.rows, List.mem_flatMap, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
    false_or, Row.ending.injEq, List.mem_filter, beq_iff_eq] at m
  obtain ⟨_, _, ⟨_, _, _⟩, ⟨m, rfl⟩, rfl, rfl, rfl⟩ := m
  exact m

theorem row_cross {u' : Units} {q' : List (Nat × List Nat)} (w : Whole s u q) (w' : Whole s u' q') {r : Row} (m : r ∈ s.rows) :
    (s.limit u' r).cap * u.of (s.limit u r).dim = (s.limit u r).cap * u'.of (s.limit u r).dim ∧
    ((s.limit u r).stay ≠ 0 → s.pools.isEmpty = true) := by
  cases r with
  | count h d cap =>
    have ge := row_dim m
    refine ⟨?_, fun e => absurd rfl e⟩
    show cap * u.of d = cap * u'.of d
    rw [of_ge w ge, of_ge w' ge]
  | ending h d cap =>
    have e := w.ends _ (row_end m)
    constructor
    · have := units_cross (w'.ends _ (row_end m)).2 e.2
      simp only [Snapshot.limit]
      rw [Nat.mul_right_comm, this, Nat.mul_right_comm]
    · intro z
      have c := w.credit s.credit[d] (List.getElem_mem e.1)
      simp only [Snapshot.limit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem e.1, Option.getD_some] at z
      rcases c.2.2 with e | e
      · simp [e]
      · omega
  | amount h d cap =>
    simp only [Snapshot.rows, List.mem_flatMap, List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false,
      or_false, Row.amount.injEq] at m
    obtain ⟨k, hk, p, hp, rfl, rfl, rfl⟩ := m
    have hp := List.mem_zipIdx_iff_getElem?.mp hp
    have hc : ∃ xs, s.capacity[k-1]? = some xs := by
      cases e : s.capacity[k-1]? with
      | none => simp [e] at hp
      | some xs => exact ⟨xs, rfl⟩
    obtain ⟨xs, hc⟩ := hc
    rw [hc, Option.getD_some] at hp
    have mem := List.mem_of_getElem? hc
    constructor
    · have := units_cross ((w'.capacity xs mem).2 _ _ hp) ((w.capacity xs mem).2 _ _ hp)
      simp only [Snapshot.limit]
      rw [Nat.mul_right_comm, this, Nat.mul_right_comm]
    · intro z
      have lt : p.2 < s.credit.length := by
        rw [← (w.capacity xs mem).1]
        exact (List.getElem?_eq_some_iff.mp hp).1
      have c := w.credit s.credit[p.2] (List.getElem_mem lt)
      simp only [Snapshot.limit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some] at z
      rcases c.2.2 with e | e
      · simp [e]
      · omega

theorem same_loads (w : Whole s u q) (wv : Whole s v.units v.q)
    (ok : (s.case v.units v.way v.q).shared s.credit.length v.gone = true)
    (g : Good ((s.case u v.way q).raise up) f ret)
    (m : ∀ g, v.gone = some g → ∀ (i : Nat) (r : Request), s.vms[i]? = some r →
      (i ∈ g ↔ spot (s.pools.map (·.service)) r.service ≠ 0 ∧ f i = 0)) {h : Nat} {cap : Key → Nat} :
    ∀ i x x', ((s.case u v.way q).raise up).jobs[i]? = some x → ((v.lone s).raise cap).jobs[i]? = some x' →
      x.src = h → f i ≠ 0 → x.before = x.quantities → x'.before = x'.quantities := by
  intro i x x' hx hx' _ n e
  obtain ⟨r, hr, rfl⟩ := job_get (way := v.way) hx
  have hx' : x' = { s.job v.units v.q r i with allowed := if v.shut i then [] else r.allowed } := by
    simp only [View.lone, Case.raise, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, hr] at hx'
    simpa using hx'.symm
  subst hx'
  have mem := List.mem_of_getElem? hr
  have share (z : spot (s.pools.map (·.service)) r.service ≠ 0) {d : Nat} (lt : d < s.credit.length) :=
    share_cross w wv ok g (fun gs e j y hy z => by simpa [z] using m gs e j y hy) hr z n lt
  have len := wants_length wv mem i
  have len' := wants_length w mem i
  have lb (u' : Units) : (tally u' r.demand).length = s.credit.length := by simp [tally, (w.demand r mem).1]
  · by_cases z : spot (s.pools.map (·.service)) r.service = 0
    · show (s.job v.units v.q r i).before = (s.job v.units v.q r i).quantities
      simp [Snapshot.job, z]
    · show (s.job v.units v.q r i).before = (s.job v.units v.q r i).quantities
      have e : (s.job u q r i).before = (s.job u q r i).quantities := e
      rw [quantities_eq]
      show tally v.units r.demand ++ _ = _
      congr 1
      apply List.ext_getElem?
      intro d
      by_cases lt : d < s.credit.length
      · have := (share z lt).2 (by rw [e])
        simp only [quantities_eq, show ∀ u' q', (s.job u' q' r i).before = tally u' r.demand ++ s.caps.map
          (fun p => if r.service = p.1 then 1 else 0) from fun _ _ => by simp [Snapshot.job],
          List.getD_eq_getElem?_getD] at this
        have l1 := lb v.units
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega),
          List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
        simpa using this
      · have l1 := lb v.units
        rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem view_link (w : Whole s u q) (wv : Whole s v.units v.q)
    (ok : (s.case v.units v.way v.q).shared s.credit.length v.gone = true)
    (g : Good ((s.case u v.way q).raise up) f ret)
    (m : ∀ g, v.gone = some g → ∀ (i : Nat) (r : Request), s.vms[i]? = some r →
      (i ∈ g ↔ spot (s.pools.map (·.service)) r.service ≠ 0 ∧ f i = 0)) :
    Link ((s.case u v.way q).raise up) ((v.lone s).raise ((v.lone s).lift v.units up)) f v.units.of u.of (fun d => d) s.pools.isEmpty := by
  have alone {r : Request} {i : Nat} {u' : Units} {q' : List (Nat × List Nat)}
      (z : spot (s.pools.map (·.service)) r.service = 0) :
      (s.job u' q' r i).before = (s.job u' q' r i).quantities := by simp [Snapshot.job, z]
  refine ⟨fun d => ⟨wv.pos d, w.pos d⟩, rfl, rfl, rfl, rfl, rfl, rfl, by simp [View.lone, Case.raise, Snapshot.case],
    ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro i x x' hx hx'
    obtain ⟨r, hr, rfl⟩ := job_get (way := v.way) hx
    have hx' : x' = { s.job v.units v.q r i with allowed := if v.shut i then [] else r.allowed } := by
      simp only [View.lone, Case.raise, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, hr] at hx'
      simpa using hx'.symm
    subst hx'
    have mem := List.mem_of_getElem? hr
    have share (z : spot (s.pools.map (·.service)) r.service ≠ 0) (n : f i ≠ 0 ∨ s.pools.isEmpty = true)
        {d : Nat} (lt : d < s.credit.length) := share_cross w wv ok g (fun gs e j y hy z => by simpa [z] using m gs e j y hy) hr z (n.resolve_right fun e => by
          simp [List.isEmpty_iff.mp e, spot] at z) lt
    have len := wants_length wv mem i
    have len' := wants_length w mem i
    have lb (u' : Units) : (tally u' r.demand).length = s.credit.length := by simp [tally, (w.demand r mem).1]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun z a => ?_, fun d _ => before_cross w wv mem i d, fun n d _ => ?_, alone, rfl⟩
    · have : v.shut i = false := by
        unfold View.shut
        cases h : v.gone with
        | none => rfl
        | some gs =>
          by_cases y : i ∈ gs
          · exact absurd ((m gs h i r hr).mp y).2 z
          · simpa using y
      show f i ∈ if v.shut i then [] else r.allowed
      rw [this]; exact a
    · by_cases z : spot (s.pools.map (·.service)) r.service = 0
      · show (s.job v.units v.q r i).quantities.getD d 0 * _ ≤ _
        rw [← alone z, ← alone z]
        exact Nat.le_of_eq (before_cross w wv mem i d)
      · by_cases lt : d < s.credit.length
        · exact (share z n lt).1
        · show (s.job v.units v.q r i).quantities.getD d 0 * _ ≤ _
          rw [of_ge w (by omega), of_ge wv (by omega), quantities_eq, quantities_eq, List.getD_eq_getElem?_getD,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), len, len']
          exact Nat.le_refl _
  · intro l' hl'
    obtain ⟨_, h1, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨_, h2, rfl⟩ := List.mem_map.mp h1
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h2
    refine ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    have ⟨sum0, credit⟩ : (s.limit v.units r).cap * u.of (s.limit u r).dim = (s.limit u r).cap * v.units.of (s.limit u r).dim ∧
        ((s.limit u r).stay ≠ 0 → s.pools.isEmpty = true) := row_cross w wv hr
    have same : (s.limit v.units r).host = (s.limit u r).host ∧ (s.limit v.units r).dim = (s.limit u r).dim ∧
        (s.limit v.units r).physical = (s.limit u r).physical ∧ (s.limit v.units r).stay = (s.limit u r).stay ∧
        (s.limit v.units r).free = (s.limit u r).free := by cases r <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    have last : (s.limit v.units r).last = (s.limit u r).last := by cases r <;> rfl
    have key : keyOf { s.limit v.units r with soft := none } = keyOf (s.limit u r) := by cases r <;> rfl
    refine ⟨same.1, same.2.1, same.2.2.1, ⟨same.2.2.2.1, last⟩, same.2.2.2.2, credit, ?_, fun sel => ⟨by cases r <;> exact sel, fun _ => .inr (same_loads w wv ok g m)⟩⟩
    have b0 := w.pos (s.limit u r).dim
    dsimp only [Function.comp]
    rw [key]
    unfold Case.lift
    split
    · rename_i z
      left
      rw [z]; exact sum0
    · right
      have mem : { s.limit v.units r with soft := none } ∈ (v.lone s).limits := by
        simp only [View.lone, List.mem_map, Snapshot.case]
        exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have big := single_le (start (v.lone s)) mem
      have at_dim : (match keyOf (s.limit u r) with | .capacity _ d | .ending _ d => v.units.of d | _ => 1) = v.units.of (s.limit u r).dim := by
        cases r with
        | amount h d cap => rfl
        | ending h d cap => rfl
        | count h d cap => exact (of_ge wv (row_dim hr)).symm
      rw [at_dim]
      refine ⟨Nat.le_trans big (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)), ?_⟩
      rw [Nat.add_mul, Nat.add_mul, sum0]
      refine Nat.add_le_add_left (Nat.le_trans ?_ (Nat.mul_le_mul_left _ b0)) _
      omega
  · intro k' hk'
    simp only [View.lone, Case.raise, Snapshot.case, Option.mem_def, Option.map_eq_some_iff] at hk' ⊢
    obtain ⟨k, hk, rfl⟩ := hk'
    exact ⟨_, ⟨k, hk, rfl⟩, Nat.add_le_add_left (lift_le _ _ _ _ rfl) _⟩
  · intro p' hp'
    simp only [View.lone, Case.raise, Snapshot.case, List.mem_map] at hp'
    obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hp'
    exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩, rfl, Nat.add_le_add_left (lift_le _ _ _ _ rfl) _⟩
  · intro p' hp'
    simp only [View.lone, Case.raise, List.mem_map] at hp'
    obtain ⟨p, hp, rfl⟩ := hp'
    simp only [Snapshot.case, List.mem_map] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    exact ⟨rfl, _, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl, rfl⟩
  · intro e x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨r, _, rfl⟩ := job_get (way := v.way) hi
    simp [Snapshot.job, List.isEmpty_iff.mp e, spot]
  · intro p hp
    exact ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, rfl⟩
  · intro l' hl' ph x' hx'
    simp only [View.lone, Case.raise, List.map_map, List.mem_map, Snapshot.case] at hl' hx'
    obtain ⟨r, hr, rfl⟩ := hl'
    obtain ⟨y, hy, rfl⟩ := hx'
    cases r with
    | amount h d cap => simp [Snapshot.limit] at ph
    | ending h d cap => simp [Snapshot.limit] at ph
    | count h d cap =>
      have mem := List.fst_mem_of_mem_zipIdx hy
      have ge := row_dim hr
      have l1 := wants_length wv mem y.2
      have l2 : (tally v.units y.1.demand).length = s.credit.length := by simp [tally, (w.demand _ mem).1]
      show (s.job v.units v.q y.1 y.2).quantities[d]?.getD 0 * _ = (s.job v.units v.q y.1 y.2).before[d]?.getD 0 * _
      rw [quantities_eq, show (s.job v.units v.q y.1 y.2).before = tally v.units y.1.demand ++ s.caps.map
        (fun p => if y.1.service == p.1 then 1 else 0) from rfl, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), l1, l2]

/-- The VMs that a plan removes, listed as in `choices`. -/
def Snapshot.left (s : Snapshot) (f : Nat → Nat) (ps : List Shrink) : List Nat :=
  ps.flatMap fun p => (s.members p).filter (f · == 0)

theorem spot_of {xs : List Nat} (nd : xs.Nodup) {j a : Nat} (h : xs[j]? = some a) (b : Nat) :
    spot xs b = j+1 ↔ b = a := by
  obtain ⟨lt, h⟩ := List.getElem?_eq_some_iff.mp h
  unfold spot
  constructor
  · intro e
    split at e
    · rename_i m
      have m : b ∈ xs := by simpa using m
      have e : xs.idxOf b = j := by omega
      subst e
      rw [← h, List.getElem_idxOf]
    · omega
  · rintro rfl
    subst h
    rw [ite_eq_left (by simp), nd.idxOf_getElem]

theorem spot_some {xs : List Nat} {b : Nat} (z : spot xs b ≠ 0) : b ∈ xs := by
  unfold spot at z
  split at z
  · rename_i m; simpa using m
  · exact absurd rfl z

theorem mem_members {p : Shrink} {i : Nat} : i ∈ s.members p ↔ ∃ r, s.vms[i]? = some r ∧ r.service = p.service ∧ r.src ≠ 0 := by
  simp only [Snapshot.members, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨⟨r, j⟩, ⟨h, e⟩, rfl⟩
    exact ⟨r, List.mem_zipIdx_iff_getElem?.mp h, e⟩
  · rintro ⟨r, h, e⟩
    exact ⟨(r, i), ⟨List.mem_zipIdx_iff_getElem?.mpr h, e⟩, rfl⟩

/-- Only a VM that already has a host can be one that a pool removes. -/
theorem gone_src {way : Share} (g : Good ((s.case u way q).raise up) f ret) {i : Nat} {r : Request} (hr : s.vms[i]? = some r)
    (n : spot (s.pools.map (·.service)) r.service ≠ 0) (z : f i = 0) : r.src ≠ 0 := by
  have hx : ((s.case u way q).raise up).jobs[i]? = some (s.job u q r i) := by
    simp [Case.raise, Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, hr]
  have pl := valid_put.mp (job_ok g hx)
  rcases pl.2.1 z with o | o
  · exact absurd (pl.1 o).2 n
  · exact o.2

theorem mem_left {way : Share} (g : Good ((s.case u way q).raise up) f ret) {i : Nat} {r : Request} (hr : s.vms[i]? = some r) :
    i ∈ s.left f s.pools ↔ spot (s.pools.map (·.service)) r.service ≠ 0 ∧ f i = 0 := by
  simp only [Snapshot.left, List.mem_flatMap, List.mem_filter, mem_members, beq_iff_eq]
  constructor
  · rintro ⟨p, hp, ⟨r', hr', e, _⟩, z⟩
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    refine ⟨?_, z⟩
    rw [e, spot, ite_eq_left (by simpa using ⟨p, hp, rfl⟩)]
    omega
  · rintro ⟨n, z⟩
    obtain ⟨p, hp, e⟩ := List.mem_map.mp (spot_some n)
    exact ⟨p, hp, ⟨r, hr, e.symm, gone_src g hr n z⟩, z⟩

theorem mem_choices (ps : List Shrink) (h : ∀ p ∈ ps, ((s.members p).filter (f · == 0)).length = p.remove) :
    s.left f ps ∈ ps.foldr (fun p rest => (pick p.remove (s.members p)).flatMap fun g => rest.map (g ++ ·)) [[]] := by
  induction ps with
  | nil => simp [Snapshot.left]
  | cons p ps ih =>
    rw [List.foldr_cons]
    refine List.mem_flatMap.mpr ⟨(s.members p).filter (f · == 0), ?_, ?_⟩
    · rw [← h p (by simp)]; exact mem_pick List.filter_sublist
    · exact List.mem_map.mpr ⟨_, ih fun q hq => h q (List.mem_cons_of_mem _ hq), rfl⟩

theorem pool_kids {way : Share} (g : Good ((s.case u way q).raise up) f ret) {p : Pool} (hp : p ∈ (s.case u way q).pools) :
    (sumJobs (s.case u way q) fun x i => if x.pool = p.id && !(f i == 0) then 1 else 0) + p.remove =
      (sumJobs (s.case u way q) fun x _ => if x.pool = p.id then 1 else 0) ∧
    0 < sumJobs (s.case u way q) fun x i => if x.pool = p.id && !(f i == 0) then 1 else 0 := by
  have w := g.2.2.2.2.1 p hp
  simp only [poolOK, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at w
  have w := w.1
  have e1 : ((((s.case u way q).raise up).plan f ret).jobs.filter fun x => x.pool == p.id).length =
      sumJobs (s.case u way q) fun x _ => if x.pool = p.id then 1 else 0 := by
    rw [length_filter_sum, sum_plan, sum_raise]
    simp [put]
  have e2 : ((((s.case u way q).raise up).plan f ret).jobs.filter (fun x => x.pool == p.id) |>.filter fun x => x.dst != 0).length =
      sumJobs (s.case u way q) fun x i => if x.pool = p.id && !(f i == 0) then 1 else 0 := by
    rw [List.filter_filter, length_filter_sum, sum_plan, sum_raise]
    unfold sumJobs
    congr 1
    apply List.map_congr_left
    intro y _
    by_cases a : f y.2 = 0 <;> by_cases b : y.1.pool = p.id <;> simp [put, a, b]
  rw [← e1, ← e2]
  exact ⟨w.2, Nat.pos_of_ne_zero w.1.2⟩

theorem left_choice (w : Whole s u q) {way : Share} (g : Good ((s.case u way q).raise up) f ret) :
    s.left f s.pools ∈ s.choices := by
  refine mem_choices s.pools fun p hp => ?_
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  have k := (pool_kids g (p := ⟨j+1, p.remove, p.share way⟩) (List.mem_map.mpr ⟨(p, j), List.mem_zipIdx_iff_getElem?.mpr hj, rfl⟩)).1
  change (sumJobs (s.case u way q) fun x i => if x.pool = j+1 && !(f i == 0) then 1 else 0) + p.remove =
    sumJobs (s.case u way q) fun x _ => if x.pool = j+1 then 1 else 0 at k
  have at_j : (s.pools.map (·.service))[j]? = some p.service := by simp [hj]
  have sp := spot_of w.nodup at_j
  have e : ((s.members p).filter (f · == 0)).length +
      (sumJobs (s.case u way q) fun x i => if x.pool = j+1 && !(f i == 0) then 1 else 0) =
      sumJobs (s.case u way q) fun x _ => if x.pool = j+1 then 1 else 0 := by
    rw [sum_case, sum_case, Snapshot.members, List.filter_map, List.length_map, List.filter_filter, length_filter_sum,
      ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro y hy
    have : (s.job u q y.1 y.2).pool = j+1 ↔ y.1.service = p.service := sp y.1.service
    by_cases a : f y.2 = 0 <;> by_cases b : y.1.service = p.service
    · have := gone_src g (List.mem_zipIdx_iff_getElem?.mp hy) (by rw [(sp y.1.service).mpr b]; omega) a
      simp_all
    all_goals simp [this, a, b]
  omega

/-- A proportional split leaves someone with a load to share by. -/
theorem not_barren (w : Whole s u q) {way : Share} (g : Good ((s.case u way q).raise up) f ret) {u' : Units}
    (w' : Whole s u' []) : (s.case u' way []).barren s.credit.length (s.left f s.pools) = false := by
  cases e : (s.case u' way []).barren s.credit.length (s.left f s.pools) with
  | false => rfl
  | true =>
    exfalso
    simp only [Case.barren, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.mem_range] at e
    obtain ⟨p, hp, share, d, lt, t0, r0⟩ := e
    have hp : p ∈ (s.case u way q).pools := hp
    have po := g.2.2.2.2.1 p hp
    have some_ := (pool_kids g hp).2
    obtain ⟨i, r, hr, z⟩ : ∃ i r, s.vms[i]? = some r ∧ f i ≠ 0 := by
      refine Classical.byContradiction fun no => ?_
      have : (sumJobs (s.case u way q) fun x i => if x.pool = p.id && !(f i == 0) then 1 else 0) ≤
          sumJobs (s.case u way q) fun _ _ => 0 := by
        refine sumJobs_le fun x i hx => ?_
        obtain ⟨r, hr, rfl⟩ := job_get hx
        have : f i = 0 := Decidable.byContradiction fun z => no ⟨i, r, hr, z⟩
        simp [this]
      have z : (sumJobs (s.case u way q) fun _ _ => 0) = 0 := by simp [sumJobs, zero_sum]
      omega
    have hx : ((s.case u way q).raise up).jobs[i]? = some (s.job u q r i) := by
      simp [Case.raise, Snapshot.case, List.getElem?_map, List.getElem?_zipIdx, hr]
    have pl := valid_put.mp (job_ok g hx)
    obtain ⟨l0, hl0, dim, ph, pos⟩ := dim_limit (way := way) w (pl.2.2.1 z).1 lt
    simp only [poolOK, Bool.and_eq_true, List.all_eq_true] at po
    have po := po.2 _ (List.mem_map.mpr ⟨l0, hl0, rfl⟩)
    rw [ite_eq_left (by simpa using ph)] at po
    simp only [share, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at po
    have sums (m : Nat → Bool) (k : ∀ (i : Nat) (r : Request), s.vms[i]? = some r → (s.job u q r i).pool = p.id →
        (m i = true ↔ f i = 0)) : (s.case u way q).pooled p.id d m = 0 → sumJobs (s.case u way q) (fun x i =>
          if x.pool = p.id && !(f i == 0) then initial x { l0 with cap := l0.cap + up (keyOf l0) } else 0) = 0 := by
      intro z
      have := pooled_mul (s.case u way q) p.id d m (l0.stay + l0.free)
      rw [z, Nat.zero_mul] at this
      refine Nat.le_zero.mp (Nat.le_trans (sumJobs_le fun x i hx => ?_) (Nat.le_of_eq this.symm))
      obtain ⟨r, hr, rfl⟩ := job_get hx
      by_cases b : (s.job u q r i).pool = p.id
      · have := k i r hr b
        have ini : initial (s.job u q r i) { l0 with cap := l0.cap + up (keyOf l0) } =
            (s.job u q r i).before.getD d 0 * (l0.stay + l0.free) := by
          rw [← dim]; simp only [initial, List.getD_eq_getElem?_getD]
        rw [ini]
        by_cases a : f i = 0
        · simp [a]
        · have : m i = false := by simpa using fun h => a (this.mp h)
          simp [a, b, this]
      · simp [b]
    have back (m : Nat → Bool) : (s.case u' way []).pooled p.id d m = 0 → (s.case u way q).pooled p.id d m = 0 := by
      intro z
      have := pooled_cross (way := way) (way' := way) w w' p.id d m
      rw [z, Nat.zero_mul] at this
      exact (Nat.mul_eq_zero.mp this.symm).resolve_right (Nat.pos_iff_ne_zero.mp (w'.pos d))
    rcases po.1 with h | h
    · refine t0 ?_
      rw [filter_plan, sum_raise] at h
      have := pooled_cross (way := way) (way' := way) w w' p.id d fun _ => false
      have e : (s.case u way q).pooled p.id d (fun _ => false) * (l0.stay + l0.free) = 0 := by
        rw [pooled_mul]
        refine Eq.trans ?_ h
        simp [put, initial, dim, List.getD_eq_getElem?_getD]
      rw [(Nat.mul_eq_zero.mp e).resolve_right (by omega), Nat.zero_mul] at this
      exact (Nat.mul_eq_zero.mp this).resolve_right (Nat.pos_iff_ne_zero.mp (w.pos d))
    · refine h ?_
      rw [List.filter_filter, filter_plan, sum_raise]
      have := sums (s.left f s.pools).contains (fun i r hr b => by
        have h0 : p.id ≠ 0 := by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
          exact Nat.succ_ne_zero _
        have : spot (s.pools.map (·.service)) r.service ≠ 0 := by rw [← b] at h0; exact h0
        rw [List.contains_iff_mem, mem_left g hr]
        exact ⟨(·.2), fun z => ⟨this, z⟩⟩) (back _ r0)
      refine Eq.trans ?_ this
      unfold sumJobs
      congr 1
      apply List.map_congr_left
      intro y _
      by_cases a : f y.2 = 0 <;> by_cases b : y.1.pool = p.id <;> simp [put, a, b, initial]

/-- f and ret make a plan of the snapshot, under every way of sharing, once the
limits in ks are raised, and P holds of the case. Each way may read the amounts
in units of its own. -/
def Snapshot.Works (s : Snapshot) (ks : List Key) (P : Case → Prop) (f : Nat → Nat) (ret : List Nat) : Prop :=
  ∀ way ∈ s.ways, ∃ c, s.Reads way c ∧ ∃ up : Key → Nat, (∀ k, k ∉ ks → up k = 0) ∧
    Good (c.raise up) f ret ∧ P (c.raise up)

/-- The plan is one for the first way of sharing in v. -/
def Snapshot.Enters (s : Snapshot) (ks : List Key) (P : Case → Prop) (f : Nat → Nat) (ret : List Nat) (v : View) : Prop :=
  s.whole v.units v.q = true ∧ ∃ u q, s.whole u q = true ∧ ∃ up : Key → Nat, (∀ k, k ∉ ks → up k = 0) ∧
    Good ((s.case u v.way q).raise up) f ret ∧ P ((s.case u v.way q).raise up) ∧
    Link ((s.case u v.way q).raise up) ((v.lone s).raise ((v.lone s).lift v.units up)) f v.units.of u.of (fun d => d) s.pools.isEmpty

/-- Every plan is a plan of some view. -/
theorem covered {cv : Cover} (ok : s.covers cv = true) {ks : List Key} {P : Case → Prop} (g : s.Works ks P f ret) :
    ∃ v ∈ cv.views, s.Enters ks P f ret v ∧ ∀ o, v.other = some o → s.pools ≠ [] ∧ s.Enters ks P f ret (v.mate o) := by
  simp only [Snapshot.covers, Bool.and_eq_true, List.all_eq_true] at ok
  have one (v : View) (ok : (s.ways.contains v.way = true ∧ s.whole v.units v.q = true) ∧
      (s.case v.units v.way v.q).shared s.credit.length v.gone = true)
      (m : ∀ g, v.gone = some g → g = s.left f s.pools) : s.Enters ks P f ret v := by
    obtain ⟨⟨h1, h2⟩, h3⟩ := ok
    obtain ⟨_, ⟨u, q, w, rfl⟩, up, z, g, r⟩ := g v.way (by simpa using h1)
    exact ⟨h2, u, q, w, up, z, g, r, view_link (whole_iff w) (whole_iff h2) h3 g fun gs e i r hr => by
      rw [m gs e]; exact mem_left g hr⟩
  have enter (v : View) (hv : v ∈ cv.views) (m : ∀ g, v.gone = some g → g = s.left f s.pools) : ∃ v ∈ cv.views,
      s.Enters ks P f ret v ∧ ∀ o, v.other = some o → s.pools ≠ [] ∧ s.Enters ks P f ret (v.mate o) := by
    have h := ok.1 v hv
    refine ⟨v, hv, one v h.1 m, fun o e => ?_⟩
    have h := h.2
    rw [e] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    exact ⟨h.1, one (v.mate o) h.2 m⟩
  have ne : ∃ way, way ∈ s.ways := by
    unfold Snapshot.ways
    split
    · exact ⟨.equal, by simp⟩
    · rename_i ws h
      exact List.exists_mem_of_ne_nil _ h
  have two := ok.2
  rw [Bool.or_eq_true] at two
  rcases two with h | h
  · obtain ⟨v, hv, e⟩ := List.any_eq_true.mp h
    exact enter v hv fun gs h => by simp [h] at e
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨way, hw⟩ := ne
    obtain ⟨_, ⟨u, q, w, rfl⟩, up, z, g', _⟩ := g way hw
    have := h.2 _ (left_choice (whole_iff w) g')
    rw [Bool.or_eq_true] at this
    rcases this with h | b
    · obtain ⟨v, hv, e⟩ := List.any_eq_true.mp h
      exact enter v hv fun gs h => by simpa [h] using e
    · obtain ⟨way, hw, b⟩ := List.any_eq_true.mp b
      obtain ⟨_, ⟨u, q, w, rfl⟩, up, z, g', _⟩ := g way hw
      rw [not_barren (whole_iff w) g' (whole_iff h.1)] at b
      contradiction

theorem raise_zero {c : Case} (z : ∀ k, up k = 0) : c.raise up = c := by
  cases c; simp [Case.raise, z]

theorem lift_zero (c : Case) (units : Units) {k : Key} (z : up k = 0) : c.lift units up k = 0 := by
  simp [Case.lift, z]

theorem hosts_pos {way : Share} : ∀ l ∈ ((s.case u way q).raise up).limits, l.host ≠ 0 := by
  intro l hl
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hl
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  obtain ⟨h, m, hr⟩ := List.mem_flatMap.mp hr
  have pos : h ≠ 0 := by
    have := (List.mem_filter.mp m).1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp this
    omega
  simp only [List.mem_append] at hr
  rcases hr with (hr | hr) | hr <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr <;> exact pos

theorem open_soft (up : Key → Nat) : ∀ l ∈ ((v.lone s).raise up).limits, l.soft = none := by
  intro l hl
  obtain ⟨_, h, rfl⟩ := List.mem_map.mp hl
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

/-! A plan that fits a and b fits their join. Each half of the join's limits links to one of them. -/

structure Mates (n : Nat) (a b : Case) : Prop where
  soft : (∀ l ∈ a.limits, l.soft = none) ∧ ∀ l ∈ b.limits, l.soft = none
  bare : a.moveIn = []
  size : b.jobs.length = a.jobs.length
  remove : b.remove = a.remove
  online : b.online = a.online
  apart : b.apart = a.apart
  noWorse : b.noWorse = a.noWorse
  forbidden : b.forbidden = a.forbidden
  spreads : b.spreads = a.spreads
  maxMoves : b.maxMoves = a.maxMoves
  moveCaps : b.moveCaps = a.moveCaps
  pools : b.pools = a.pools
  changed : b.changedOnly = a.changedOnly
  twin : ∀ (i : Nat) (x y : VM), a.jobs[i]? = some x → b.jobs[i]? = some y → x.before.length = n ∧ x.quantities.length = n ∧
    y.src = x.src ∧ y.cost = x.cost ∧ y.optional = x.optional ∧ y.pool = x.pool ∧ y.group = x.group ∧
    y.allowed = x.allowed ∧ (x.pool = 0 → x.before = x.quantities ∧ y.before = y.quantities)
  kind : ∀ (i : Nat) (x y : VM), a.jobs[i]? = some x → b.jobs[i]? = some y → y.service = x.service
  dims : ∀ l ∈ a.limits, l.dim < n ∧ l.stay = 0 ∧ l.host ≠ 0
  stay : ∀ l ∈ b.limits, l.stay = 0 ∧ l.host ≠ 0
  share : ∀ p ∈ a.pools, p.share = .any
  service : ∀ l ∈ a.limits, l.physical = false → ∀ x ∈ a.jobs, qty x l = initial x l

section join
variable {n : Nat} {a b : Case} {f : Nat → Nat} {ret : List Nat}

theorem join_get {i : Nat} {z : VM} (h : (a.join n b).jobs[i]? = some z) :
    ∃ x y, a.jobs[i]? = some x ∧ b.jobs[i]? = some y ∧
      z = { x with before := x.before ++ y.before, quantities := x.quantities ++ y.quantities } := by
  simp only [Case.join, List.getElem?_zipWith] at h
  cases hx : a.jobs[i]? with
  | none => simp [hx] at h
  | some x =>
    cases hy : b.jobs[i]? with
    | none => simp [hx, hy] at h
    | some y => exact ⟨x, y, rfl, rfl, by simpa [hx, hy] using h.symm⟩

theorem fair_same {a b : Case} {l : Limit} (e : l.fair a b = true) : l.selected = true ∧ (a.changedOnly = true →
    (∃ x ∈ a.jobs, x.src = l.host ∧ x.before ≠ x.quantities) ∨ ∀ (i : Nat) (x y : VM), a.jobs[i]? = some x → b.jobs[i]? = some y → x.src = l.host → x.before = x.quantities → y.before = y.quantities) := by
  simp only [Limit.fair, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true, bne_iff_ne, beq_iff_eq] at e
  refine ⟨e.1, fun c => ?_⟩
  rcases e.2 with (o | o) | o
  · simp [c] at o
  · exact .inl o
  refine .inr fun i x y hx hy h s => ?_
  have := o (x, y) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.zip, List.getElem?_zipWith, hx, hy]⟩)
  rcases this with (w | w) | w
  · exact absurd h w
  · exact absurd s w
  · exact w

def Case.first (n : Nat) (a b : Case) : Case :=
  { a.join n b with limits := a.limits.map fun l => { l with selected := l.fair a b } }

def Case.second (n : Nat) (a b : Case) : Case :=
  { a.join n b with limits := (b.limits.filter (·.physical)).map fun l => { l with dim := l.dim + n, selected := l.fair b a } }

theorem first_link (t : Mates n a b) : Link a (a.first n b) f (fun _ => 1) (fun _ => 1) (fun d => d) false := by
  refine ⟨fun _ => ⟨Nat.one_pos, Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, by simp, ?_, ?_⟩
  · simp [Case.first, Case.join, t.size]
  · intro i x z hx hz
    obtain ⟨x', y, hx', hy, rfl⟩ := join_get (n := n) hz
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    have w := t.twin i x y hx hy
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, ?_, ?_, fun p => ?_, rfl⟩
    · rintro _ ⟨l, hl, rfl⟩
      have := (t.dims l hl).1
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · rintro _ _ ⟨l, hl, rfl⟩
      have := (t.dims l hl).1
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
      exact Nat.le_refl _
    · have := w.2.2.2.2.2.2.2.2 p
      show x.before ++ y.before = x.quantities ++ y.quantities
      rw [this.1, this.2]
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    refine ⟨l, hl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun h => absurd (t.dims l hl).2.1 h, .inl rfl, fun e => ⟨(fair_same e).1, fun c => ((fair_same e).2 c).imp id fun same i x z hx hz h _ s => ?_⟩⟩
    obtain ⟨x', y, hx', hy, rfl⟩ := join_get (n := n) hz
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    show x.before ++ y.before = x.quantities ++ y.quantities
    rw [same i x y hx hy h s, s]
  · exact fun k h => ⟨k, h, Nat.le_refl _⟩
  · exact fun p h => ⟨p, h, rfl, Nat.le_refl _⟩
  · exact fun p h => ⟨t.share p h, p, h, rfl, rfl⟩
  · exact fun p h => ⟨p, h, rfl⟩
  · intro l' hl' ph z hz
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨x, y, hx, hy, rfl⟩ := join_get (n := n) hi
    have w := t.twin i x y hx hy
    have d := (t.dims l hl).1
    have := t.service l hl ph x (List.mem_of_getElem? hx)
    simp only [qty, held, initial] at this ⊢
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    exact this

theorem second_link (t : Mates n a b) : Link b (a.second n b) f (fun _ => 1) (fun _ => 1) (· + n) false := by
  refine ⟨fun _ => ⟨Nat.one_pos, Nat.one_pos⟩, t.online.symm, t.remove.symm, t.apart.symm, t.noWorse.symm, t.forbidden.symm, t.spreads.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, t.changed.symm, by simp, ?_, ?_⟩
  · simp [Case.second, Case.join, t.size]
  · intro i y z hy hz
    obtain ⟨x, y', hx, hy', rfl⟩ := join_get (n := n) hz
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    have w := t.twin i x y hx hy
    refine ⟨w.2.2.1.symm, w.2.2.2.1.symm, w.2.2.2.2.1.symm, w.2.2.2.2.2.1.symm, w.2.2.2.2.2.2.1.symm,
      fun _ h => by rw [w.2.2.2.2.2.2.2.1] at h; exact h, fun d _ => ?_, fun _ d _ => ?_, fun p => ?_, (t.kind i x y hx hy).symm⟩
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), w.1, Nat.add_sub_cancel]
    · simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), w.2.1, Nat.add_sub_cancel]
      exact Nat.le_refl _
    · have := w.2.2.2.2.2.2.2.2 (by rw [← w.2.2.2.2.2.1]; exact p)
      show x.before ++ y.before = x.quantities ++ y.quantities
      rw [this.1, this.2]
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    have hl := (List.mem_filter.mp hl).1
    refine ⟨l, hl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, fun h => absurd (t.stay l hl).1 h, .inl rfl, fun e => ⟨(fair_same e).1, fun c => ((fair_same e).2 (t.changed.trans c)).imp id fun same i y z hy hz h _ s => ?_⟩⟩
    obtain ⟨x, y', hx, hy', rfl⟩ := join_get (n := n) hz
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    show x.before ++ y.before = x.quantities ++ y.quantities
    rw [same i y x hy hx h s, s]
  · exact fun k h => ⟨k, by rw [t.maxMoves]; exact h, Nat.le_refl _⟩
  · exact fun p h => ⟨p, by rw [t.moveCaps]; exact h, rfl, Nat.le_refl _⟩
  · exact fun p h => ⟨t.share p h, p, by rw [t.pools]; exact h, rfl, rfl⟩
  · exact fun p h => ⟨p, by rw [t.pools] at h; exact h, rfl⟩
  · intro l' hl' ph
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    have := (List.mem_filter.mp hl).2
    exact absurd (this.symm.trans ph) (by simp)

theorem join_good (t : Mates n a b) (ga : Good a f ret) (gb : Good b f ret) : Good (a.join n b) f ret := by
  have ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := (first_link (f := f) t).good ga fun l hl => (t.dims l hl).2.2
  have h := (second_link (f := f) t).good gb fun l hl => (t.stay l hl).2
  refine ⟨g1, g2, g3, g4, fun p hp => ?_, g6, fun l hl => ?_, g8, g9, g10, g11⟩
  · have x := g5 p hp
    have y := h.2.2.2.2.1 p hp
    simp only [poolOK, Bool.and_eq_true, List.all_eq_true] at x y ⊢
    refine ⟨x.1, fun l hl => ?_⟩
    rcases List.mem_append.mp hl with hl | hl
    · exact x.2 l hl
    · exact y.2 l hl
  · rcases List.mem_append.mp hl with hl | hl
    · exact g7 l hl
    · exact h.2.2.2.2.2.2.1 l hl
end join

theorem lone_mates {v : View} {o : Half} (w : Whole s v.units v.q) (w' : Whole s o.units o.q) (ne : s.pools ≠ []) :
    Mates (s.credit.length + s.caps.length) (v.lone s) ((v.mate o).lone s) := by
  have pos (v : View) : ∀ l ∈ (v.lone s).limits, l.host ≠ 0 := by
    intro l hl
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp hl
    exact hosts_pos (u := v.units) (q := v.q) (way := v.way) (up := fun _ => 0) { l with cap := l.cap + 0 }
      (List.mem_map.mpr ⟨l, h, rfl⟩)
  have stay (v : View) (w : Whole s v.units v.q) : ∀ l ∈ (v.lone s).limits, l.stay = 0 := by
    intro l hl
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    refine Decidable.byContradiction fun z => ne ?_
    exact List.isEmpty_iff.mp ((row_cross w w hr).2 z)
  have size (v : View) (w : Whole s v.units v.q) {r : Request} (m : r ∈ s.vms) (i : Nat) :
      (s.job v.units v.q r i).before.length = s.credit.length + s.caps.length ∧
      (s.job v.units v.q r i).quantities.length = s.credit.length + s.caps.length := by
    rw [quantities_eq]
    simp [Snapshot.job, tally, (w.demand r m).1, wants_length w m]
  have soft (v : View) : ∀ l ∈ (v.lone s).limits, l.soft = none := by
    intro l hl
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    rfl
  refine ⟨⟨soft v, soft (v.mate o)⟩, rfl, by simp [View.lone, Snapshot.case, View.mate],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [View.lone, Snapshot.case, View.mate, Function.comp_def], rfl, ?_, ?_, fun l hl => ⟨?_, stay v w l hl, pos v l hl⟩,
    fun l hl => ⟨stay (v.mate o) w' l hl, pos _ l hl⟩, ?_, ?_⟩
  · intro i x y hx hy
    simp only [View.lone, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hx hy
    cases hr : s.vms[i]? with
    | none => simp [hr] at hx
    | some r =>
      simp only [hr, Option.map_some, Function.comp, Option.some.injEq, Nat.zero_add] at hx hy
      subst hx hy
      have := size v w (List.mem_of_getElem? hr) i
      refine ⟨this.1, this.2, rfl, rfl, rfl, rfl, rfl, rfl, fun p => ?_⟩
      have p : spot (s.pools.map (·.service)) r.service = 0 := p
      constructor
      · show (s.job v.units v.q r i).before = (s.job v.units v.q r i).quantities
        simp [Snapshot.job, p]
      · show (s.job o.units o.q r i).before = (s.job o.units o.q r i).quantities
        simp [Snapshot.job, p]
  · intro i x y hx hy
    simp only [View.lone, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hx hy
    cases hr : s.vms[i]? with
    | none => simp [hr] at hx
    | some r =>
      simp only [hr, Option.map_some, Function.comp, Option.some.injEq, Nat.zero_add] at hx hy
      subst hx hy
      rfl
  · obtain ⟨l, h, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨host, _, hr⟩ := List.mem_flatMap.mp hr
    simp only [List.mem_append] at hr
    rcases hr with (hr | hr) | hr <;> obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    · show p.2 < _
      have hp := List.mem_zipIdx_iff_getElem?.mp hp
      cases e : s.capacity[host-1]? with
      | none => simp [e] at hp
      | some xs =>
        rw [e, Option.getD_some] at hp
        have := (List.getElem?_eq_some_iff.mp hp).1
        have := (w.capacity xs (List.mem_of_getElem? e)).1
        omega
    · show s.credit.length + p.2 < _
      have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
      omega
    · exact Nat.lt_of_lt_of_le (w.ends p (List.mem_filter.mp hp).1).1 (Nat.le_add_right _ _)
  · intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    rfl
  · intro l hl ph x hx
    obtain ⟨l, h, rfl⟩ := List.mem_map.mp hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases r with
    | amount h d cap => simp [Snapshot.limit] at ph
    | ending h d cap => simp [Snapshot.limit] at ph
    | count h d cap =>
      have mem := List.fst_mem_of_mem_zipIdx hy
      have ge := row_dim hr
      have l1 := wants_length w mem y.2
      have l2 : (tally v.units y.1.demand).length = s.credit.length := by simp [tally, (w.demand _ mem).1]
      show (s.job v.units v.q y.1 y.2).quantities[d]?.getD 0 * _ = (s.job v.units v.q y.1 y.2).before[d]?.getD 0 * _
      rw [quantities_eq, show (s.job v.units v.q y.1 y.2).before = tally v.units y.1.demand ++ s.caps.map
        (fun p => if y.1.service == p.1 then 1 else 0) from rfl, List.getElem?_append_right (by omega),
        List.getElem?_append_right (by omega), l1, l2]

theorem last (P : Case → Prop) (s : Snapshot) : ∀ v ∈ [], P (View.case s v) := by simp

/-- Joins one proof per view. The case c is the view's, written out. -/
theorem each {P : Case → Prop} {v : View} {vs : List View} {c : Case} (e : c = v.case s) (h : P c)
    (t : ∀ v ∈ vs, P (v.case s)) : ∀ w ∈ v::vs, P (w.case s) :=
  List.forall_mem_cons.mpr ⟨e ▸ h, t⟩

theorem Snapshot.Enters.good {P : Case → Prop} (e : s.Enters [] P f ret v) : Good (v.lone s) f ret := by
  obtain ⟨_, u, q, _, up, z, g, _, k⟩ := e
  have := k.good g hosts_pos
  rwa [raise_zero fun k => lift_zero _ _ (z k (by simp))] at this

theorem case_good {P : Case → Prop} (e : s.Enters [] P f ret v)
    (o : ∀ o, v.other = some o → s.pools ≠ [] ∧ s.Enters [] P f ret (v.mate o)) : Good (v.case s) f ret := by
  unfold View.case
  split
  · exact e.good
  · rename_i h eq
    obtain ⟨ne, m⟩ := o h eq
    exact join_good (lone_mates (whole_iff e.1) (whole_iff m.1) ne) e.good m.good

/-- No choice of destinations and retired hosts is a plan of the snapshot. -/
def Snapshot.NoPlan (s : Snapshot) : Prop := ∀ f ret, ¬ s.Works [] (fun _ => True) f ret

theorem Snapshot.no_plan {s : Snapshot} (cv : Cover) (ok : s.covers cv = true)
    (h : ∀ v ∈ cv.views, Placement.NoPlan (v.case s)) : s.NoPlan := by
  intro f ret w
  obtain ⟨v, hv, e, o⟩ := covered ok w
  exact h v hv f ret (case_good e o)

#print axioms Snapshot.no_plan
end enter
end Placement
