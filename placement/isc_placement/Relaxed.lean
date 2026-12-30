/-!
No plan with so many moves has a better balance than this.

The certificate is a price for the load of some hosts at some time steps. Load that leaves a host saves its price there and costs that of the
place it goes to. So each move wins no more than the best of its places does, and only so many moves count.
-/
namespace Relaxed

def total (l : List α) (f : α → Int) : Int := (l.map f).sum

def top (l : List α) (f : α → Int) : Int := l.foldr (fun x m => max (f x) m) 0

/-- One resource of a host at one time step. -/
structure Row where
  /-- The part of the goal that it counts for. Without one, it is a limit at the end. -/
  goal : Option Nat
  /-- What one unit of load adds to the share of the host. -/
  factor : Nat
  start : Nat
  /-- What each VM brings, and what it takes away when it leaves. -/
  add : Nat → Nat
  sub : Nat → Nat
  limit : Nat
  price : Nat

/-- The share of the fullest host, plus how far all hosts are above the target, if there is one. -/
structure Goal where
  weight : Nat
  target : Option Nat
  /-- For the proof: how the price of each host is split between the two parts. -/
  first : Nat → Nat
  second : Nat → Nat

/-- One resource of a host at one time step, for how many whole guests still fit. The numbers are as in `Row`, and a guest needs `size`. -/
structure Cut where
  guest : Nat
  size : Nat
  start : Nat
  add : Nat → Nat
  sub : Nat → Nat
  limit : Nat
  price : Nat

/-- Room for guests: each that a host could take if it were empty and cannot take now counts `weight`, and each that all hosts together
are short of `keep` counts `short`. -/
structure Guest where
  weight : Nat
  keep : Nat
  short : Nat
  most : Nat → Nat
  /-- For the proof: the price of `keep`. -/
  extra : Nat

structure Problem where
  hosts : Nat
  vms : List Nat
  home : Nat → Nat
  /-- Where else each VM may go. -/
  may : Nat → List Nat
  cost : Nat → Nat
  most : Nat
  rows : Nat → List Row
  goals : List (Nat × Goal)
  cuts : Nat → List Cut
  guests : List (Nat × Guest)
  /-- For the proof: the scale of the prices, and what a move has to win to be among the best. -/
  scale : Nat
  least : Nat

variable (c : Problem) (a : Nat → Nat)

def change (h v : Nat) (row : Row) : Int :=
  if a v = c.home v then 0 else (if a v = h then (row.add v : Int) else 0) - (if c.home v = h then (row.sub v : Int) else 0)

/-- The load after all moves, where `a v` is the host of VM v. -/
def load (h : Nat) (row : Row) : Int := row.start + total c.vms fun v => change c a h v row

def share (k h : Nat) : Int := top (c.rows h) fun row => if row.goal = some k then row.factor * load c a h row else 0

def Goal.score (g : Goal) (k : Nat) : Int :=
  g.weight * (top (List.range c.hosts) (share c a k) + match g.target with
    | none => 0
    | some t => total (List.range c.hosts) fun h => max 0 (share c a k h - t))

def Cut.row (cut : Cut) : Row := ⟨none, 1, cut.start, cut.add, cut.sub, cut.limit, 0⟩

/-- How many whole guests fit by this resource at this time step. -/
def room (h : Nat) (cut : Cut) : Int := max 0 (cut.limit - load c a h cut.row) / cut.size

def Guest.fit (g : Guest) (k h : Nat) : Int :=
  (c.cuts h).foldr (fun cut m => if cut.guest = k then min (room c a h cut) m else m) (g.most h)

def Guest.score (g : Guest) (k : Nat) : Int :=
  g.weight * (total (List.range c.hosts) fun h => g.most h - g.fit c a k h) + g.short * max 0 (g.keep - total (List.range c.hosts) (g.fit c a k))

def score : Int := (total c.goals fun g => g.2.score c a g.1) + (total c.guests fun g => g.2.score c a g.1) + total c.vms fun v => if a v = c.home v then 0 else (c.cost v : Int)

/-- Every VM stays or goes where it may, there are at most so many moves, and every limit holds at the end. -/
structure Plan : Prop where
  goes : ∀ v ∈ c.vms, a v = c.home v ∨ a v ∈ c.may v
  few : (total c.vms fun v => if a v = c.home v then 0 else 1) ≤ c.most
  fits : ∀ h < c.hosts, ∀ row ∈ c.rows h, row.goal = none → load c a h row ≤ row.limit
  /-- A host that is within what counts for guests stays within it. -/
  stays : ∀ h < c.hosts, ∀ cut ∈ c.cuts h, cut.start ≤ cut.limit → load c a h cut.row ≤ cut.limit

def worth (row : Row) : Int := row.price * row.factor

/-- Whole guests, and the part of one that counts once the room left over is exceeded. It never overstates a sum of changes. -/
def step (size left : Nat) (t : Int) : Int := (size - left) * (t / size) + max 0 (t % size - left)

def Cut.left (cut : Cut) : Nat := (cut.limit - cut.start) % cut.size

/-- By how much a VM lowers the room when it comes, and raises it when it goes, times `size - left`. -/
def Cut.come (cut : Cut) (v : Nat) : Int := if cut.start ≤ cut.limit then step cut.size cut.left (cut.add v) else 0
def Cut.go (cut : Cut) (v : Nat) : Int := -step cut.size cut.left (-(cut.sub v : Int))

def there (v h : Nat) : Int := (total (c.rows h) fun row => worth row * row.add v) + total (c.cuts h) fun cut => cut.price * cut.come v
def here (v : Nat) : Int := (total (c.rows (c.home v)) fun row => worth row * row.sub v) + total (c.cuts (c.home v)) fun cut => cut.price * cut.go v

/-- What a VM can win beyond `least`. -/
def beyond (v : Nat) : Int :=
  let own := here c v - c.scale * c.cost v - c.least
  top (c.may v) fun h => own - there c v h

def paid (k h : Nat) : Int := total (c.rows h) fun row => if row.goal = some k then (row.price : Int) else 0

def Goal.ok (g : Goal) (k : Nat) : Bool :=
  (List.range c.hosts).all (fun h => decide (paid c k h ≤ g.first h + g.second h) && decide (g.second h ≤ c.scale * g.weight) && (g.target.isSome || g.second h == 0)) &&
  decide (total (List.range c.hosts) (fun h => (g.first h : Int)) ≤ c.scale * g.weight)

def Guest.ok (g : Guest) (k : Nat) : Bool :=
  (List.range c.hosts).all (fun h => decide ((total (c.cuts h) fun cut => if cut.guest = k then (cut.price : Int) * (cut.size - cut.left) else 0) ≤ c.scale * g.weight + g.extra)) &&
  decide (g.extra ≤ c.scale * g.short)

def ok : Bool :=
  c.guests.all (fun g => g.2.ok c g.1) &&
  (List.range c.hosts).all (fun h => (c.cuts h).all fun cut => decide (0 < cut.size) && c.guests.any fun g => g.1 == cut.guest) &&
  decide (c.guests.map (·.1)).Nodup && (
  c.goals.all (fun g => g.2.ok c g.1) &&
  (List.range c.hosts).all (fun h => (c.rows h).all fun row => match row.goal with
    | none => row.factor == 1
    | some k => c.goals.any fun g => g.1 == k) &&
  decide (c.goals.map (·.1)).Nodup &&
  c.vms.all (fun v => (c.may v).all fun h => decide (h < c.hosts)))

/-- What a cut says before any move. -/
def Cut.base (cut : Cut) (most : Nat) : Int := cut.price * ((cut.size - cut.left) * (most - (cut.limit - cut.start : Nat) / cut.size))

def bound : Int :=
  (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * row.start - if row.goal = none then (row.price : Int) * row.limit else 0)
  - (total c.goals fun g => total (List.range c.hosts) fun h => (g.2.second h : Int) * (g.2.target.getD 0 : Nat))
  + (total c.guests fun g => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = g.1 then cut.base (g.2.most h) else 0)
  - (total c.guests fun g => (g.2.extra : Int) * ((total (List.range c.hosts) fun h => (g.2.most h : Int)) - g.2.keep))
  - c.most * c.least - total c.vms (beyond c)

@[simp] theorem total_nil (f : α → Int) : total [] f = 0 := rfl
@[simp] theorem total_cons (x : α) (l : List α) (f : α → Int) : total (x :: l) f = f x + total l f := by simp [total]

theorem total_le {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    simp only [total_cons]; omega

theorem total_congr {l : List α} {f g : α → Int} (h : ∀ x ∈ l, f x = g x) : total l f = total l g :=
  Int.le_antisymm (total_le fun x hx => Int.le_of_eq (h x hx)) (total_le fun x hx => Int.le_of_eq (h x hx).symm)

theorem total_add (l : List α) (f g : α → Int) : total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [total_cons, ih]; omega

theorem total_sub (l : List α) (f g : α → Int) : total l (fun x => f x - g x) = total l f - total l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [total_cons, ih]; omega

theorem total_mul (l : List α) (k : Int) (f : α → Int) : total l (fun x => k * f x) = k * total l f := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [total_cons, ih, Int.mul_add]

theorem total_zero (l : List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem total_nonneg {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ total l f := by
  have := total_le (f := fun _ => 0) h
  rwa [total_zero] at this

theorem total_swap (l : List α) (r : List β) (f : α → β → Int) :
    total l (fun x => total r (f x)) = total r fun y => total l fun x => f x y := by
  induction l with
  | nil => simp [total_zero]
  | cons x l ih => simp only [total_cons, ih, total_add]

theorem le_total {l : List α} {f : α → Int} (h : ∀ x ∈ l, 0 ≤ f x) {x : α} (hx : x ∈ l) : f x ≤ total l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    have := h y (by simp)
    have rest := total_nonneg fun z hz => h z (List.mem_cons_of_mem y hz)
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [total_cons]; omega
    · have := ih (fun z hz => h z (by simp [hz])) hx
      simp only [total_cons]; omega

theorem total_one [DecidableEq α] {l : List α} (once : l.Nodup) (x : α) (f : α → Int) (pos : 0 ≤ f x) :
    total l (fun y => if x = y then f y else 0) ≤ f x := by
  induction l with
  | nil => simpa
  | cons y l ih =>
    have once := List.nodup_cons.1 once
    simp only [total_cons]
    by_cases e : x = y
    · subst e
      have : total l (fun y => if x = y then f y else 0) = 0 := by
        refine (total_congr fun z hz => ?_).trans (total_zero l)
        have : x ≠ z := fun e => once.1 (e ▸ hz)
        simp only [this, ↓reduceIte]
      simp [this]
    · have := ih once.2
      simp only [e, ↓reduceIte]; omega

theorem top_nonneg (l : List α) (f : α → Int) : 0 ≤ top l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x l ih => simp only [top, List.foldr_cons] at *; omega

theorem le_top {l : List α} {f : α → Int} {x : α} (hx : x ∈ l) : f x ≤ top l f := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [top, List.foldr_cons] at *
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih hx; omega

theorem worth_nonneg (row : Row) : 0 ≤ worth row := Int.mul_nonneg (by omega) (by omega)

/-- One part of the goal is worth at least what its prices say. -/
theorem goal_bound (g : Goal) (k : Nat) (good : g.ok c k = true) :
    (total (List.range c.hosts) fun h => total (c.rows h) fun row => if row.goal = some k then worth row * load c a h row else 0)
      - (total (List.range c.hosts) fun h => (g.second h : Int) * (g.target.getD 0 : Nat)) ≤ c.scale * g.score c a k := by
  simp only [Goal.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
  obtain ⟨each, once⟩ := good
  let S := share c a k
  let M := top (List.range c.hosts) S
  let W : Int := c.scale * g.weight
  let over : Nat → Int := fun h => match g.target with
    | none => 0
    | some t => max 0 (S h - t)
  have row_le : ∀ h ∈ List.range c.hosts,
      (total (c.rows h) fun row => if row.goal = some k then worth row * load c a h row else 0)
        - (g.second h : Int) * (g.target.getD 0 : Nat) ≤ (g.first h : Int) * M + W * over h := by
    intro h hh
    obtain ⟨⟨split, small⟩, none_⟩ := each h hh
    have sh : 0 ≤ S h := top_nonneg _ _
    have a1 : (total (c.rows h) fun row => if row.goal = some k then worth row * load c a h row else 0) ≤ paid c k h * S h := by
      rw [paid, Int.mul_comm, ← total_mul]
      apply total_le
      intro row hr
      by_cases e : row.goal = some k
      · have := le_top (f := fun row => if row.goal = some k then row.factor * load c a h row else 0) hr
        simp only [e, ↓reduceIte] at this ⊢
        have := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ row.price by omega)
        rw [worth, Int.mul_assoc, Int.mul_comm (S h)]
        exact this
      · simp [e]
    have a2 := Int.mul_le_mul_of_nonneg_right split sh
    have a3 : S h ≤ M := le_top hh
    have a4 := Int.mul_le_mul_of_nonneg_left a3 (show (0 : Int) ≤ g.first h by omega)
    have a5 : (g.second h : Int) * S h - (g.second h : Int) * (g.target.getD 0 : Nat) ≤ W * over h := by
      cases e : g.target with
      | none => simp [e] at none_; simp [over, e, none_]
      | some t =>
        have b1 : S h - t ≤ over h := by simp only [over, e]; omega
        have b2 : 0 ≤ over h := by simp only [over, e]; omega
        have b3 := Int.mul_le_mul_of_nonneg_left b1 (show (0 : Int) ≤ g.second h by omega)
        have b4 := Int.mul_le_mul_of_nonneg_right (show (g.second h : Int) ≤ W by simp only [W]; exact_mod_cast small) b2
        rw [Int.mul_sub] at b3
        simp only [Option.getD_some]; omega
    rw [Int.add_mul] at a2; omega
  have all := total_le row_le
  rw [total_sub, total_add, total_mul] at all
  have c1 : (total (List.range c.hosts) fun h => (g.first h : Int) * M) ≤ W * M := by
    rw [total_congr fun h _ => Int.mul_comm (g.first h : Int) M, total_mul, Int.mul_comm]
    exact Int.mul_le_mul_of_nonneg_right once (top_nonneg _ _)
  have c2 : (c.scale : Int) * g.score c a k = W * M + W * total (List.range c.hosts) over := by
    rw [← Int.mul_add, Goal.score, ← Int.mul_assoc]
    cases e : g.target <;> simp only [over, e, total_zero] <;> rfl
  omega

theorem pick {β : Type} {l : List (Nat × β)} (once : (l.map (·.1)).Nodup) (k : Nat) (hk : l.any (fun g => g.1 == k) = true) (x : Int) :
    (total l fun g => if some k = some g.1 then x else 0) = x := by
  induction l with
  | nil => simp at hk
  | cons g l ih =>
    simp only [List.map_cons, List.nodup_cons] at once
    simp only [total_cons]
    by_cases e : k = g.1
    · have : (total l fun g => if some k = some g.1 then x else 0) = 0 := by
        refine (total_congr fun q hq => ?_).trans (total_zero l)
        have : k ≠ q.1 := fun e' => once.1 (e ▸ e' ▸ List.mem_map_of_mem hq)
        simp only [Option.some.injEq, this, ↓reduceIte]
      rw [this]; simp [e]
    · have : g.1 ≠ k := fun e' => e e'.symm
      have := ih once.2 (by simpa [this] using hk)
      simp only [Option.some.injEq, e, ↓reduceIte, Int.zero_add] at *; exact this

theorem step_add {size left : Nat} (h : left < size) (s t : Int) : step size left s + step size left t ≤ step size left (s + t) := by
  have pos : (0 : Int) < size := by omega
  have a1 := Int.emod_nonneg s (show (size : Int) ≠ 0 by omega)
  have a2 := Int.emod_lt_of_pos s pos
  have b1 := Int.emod_nonneg t (show (size : Int) ≠ 0 by omega)
  have b2 := Int.emod_lt_of_pos t pos
  have e : s + t = (s % size + t % size) + size * (s / size + t / size) := by
    have := Int.mul_ediv_add_emod s size
    have := Int.mul_ediv_add_emod t size
    rw [Int.mul_add]; omega
  have d : (s + t) / size = (s % size + t % size) / size + (s / size + t / size) := by
    rw [e, Int.add_mul_ediv_left _ _ (by omega : (size : Int) ≠ 0)]
  have m : (s + t) % size = (s % size + t % size) % size := by rw [e, Int.add_mul_emod_self_left]
  simp only [step, d, m, Int.mul_add]
  by_cases c : s % size + t % size < size
  · rw [Int.ediv_eq_zero_of_lt (by omega) c, Int.emod_eq_of_lt (by omega) c]
    simp only [Int.mul_zero]; omega
  · have q : (s % size + t % size) / size = 1 := by
      rw [Int.ediv_eq_iff_of_pos pos]; omega
    have r : (s % size + t % size) % size = s % size + t % size - size := by
      have := Int.mul_ediv_add_emod (s % size + t % size) size
      rw [q] at this; omega
    rw [q, r]; omega

theorem step_zero {size left : Nat} (_h : left < size) : step size left 0 = 0 := by
  simp only [step, Int.zero_ediv, Int.zero_emod, Int.mul_zero]; omega

theorem step_nonneg {size left : Nat} (h : left < size) {t : Int} (ht : 0 ≤ t) : 0 ≤ step size left t := by
  have := Int.mul_nonneg (show (0 : Int) ≤ size - left by omega) (Int.ediv_nonneg ht (show (0 : Int) ≤ size by omega))
  simp only [step]; omega

theorem step_mono {size left : Nat} (h : left < size) {s t : Int} (le : s ≤ t) : step size left s ≤ step size left t := by
  have a := step_add h s (t - s)
  have b := step_nonneg h (show 0 ≤ t - s by omega)
  rw [show s + (t - s) = t by omega] at a; omega

theorem step_total {size left : Nat} (h : left < size) (l : List α) (f : α → Int) : total l (fun x => step size left (f x)) ≤ step size left (total l f) := by
  induction l with
  | nil => simp [step_zero h]
  | cons x l ih =>
    have := step_add h (f x) (total l f)
    simp only [total_cons]; omega

theorem step_whole {size left : Nat} (h : left < size) (z : Int) : step size left (size * z) = (size - left) * z := by
  simp only [step, Int.mul_ediv_cancel_left z (show (size : Int) ≠ 0 by omega), Int.mul_emod_right]; omega

theorem come_nonneg (cut : Cut) (h : 0 < cut.size) (v : Nat) : 0 ≤ cut.come v := by
  simp only [Cut.come]; split
  · exact step_nonneg (Nat.mod_lt _ h) (by omega)
  · exact Int.le_refl 0

theorem go_nonneg (cut : Cut) (h : 0 < cut.size) (v : Nat) : 0 ≤ cut.go v := by
  have := step_mono (left := cut.left) (Nat.mod_lt _ h) (show -(cut.sub v : Int) ≤ 0 by omega)
  rw [step_zero (show cut.left < cut.size from Nat.mod_lt _ h)] at this
  simp only [Cut.go]; omega

/-- What one move changes at a host. -/
def shift (h v : Nat) (come go : Int) : Int :=
  if a v = c.home v then 0 else (if a v = h then come else 0) - (if c.home v = h then go else 0)

theorem room_le (h : Nat) (cut : Cut) (pos : 0 < cut.size) (stays : cut.start ≤ cut.limit → load c a h cut.row ≤ cut.limit) :
    (cut.size - cut.left) * room c a h cut + total c.vms (fun v => shift c a h v (cut.come v) (cut.go v))
      ≤ (cut.size - cut.left) * ((cut.limit - cut.start : Nat) / cut.size) := by
  have lt : cut.left < cut.size := Nat.mod_lt _ pos
  let t : Nat → Int := fun v => shift c a h v (if cut.start ≤ cut.limit then (cut.add v : Int) else 0) (cut.sub v)
  have each : ∀ v ∈ c.vms, shift c a h v (cut.come v) (cut.go v) = step cut.size cut.left (t v) := by
    intro v _
    have zero := step_zero lt
    by_cases e : a v = c.home v
    · simp [t, shift, e, zero]
    · by_cases x : a v = h
      · have y : ¬ c.home v = h := fun y => e (x.trans y.symm)
        have z : ¬ h = c.home v := fun z => y z.symm
        by_cases o : cut.start ≤ cut.limit <;> simp [t, shift, x, y, z, o, zero, Cut.come]
      · by_cases y : c.home v = h <;> simp [t, shift, e, x, y, zero, Cut.go]
  rw [total_congr each]
  have s1 := step_total lt c.vms t
  have s2 := step_add lt (cut.size * room c a h cut) (total c.vms t)
  have fits : cut.size * room c a h cut ≤ max 0 (cut.limit - load c a h cut.row) := Int.mul_ediv_self_le (by omega)
  have sum : cut.size * room c a h cut + total c.vms t ≤ (cut.limit - cut.start : Nat) := by
    by_cases o : cut.start ≤ cut.limit
    · have := stays o
      have : load c a h cut.row = cut.start + total c.vms t := by
        simp only [load, Cut.row]
        congr 1
        apply total_congr; intro v _
        simp [t, change, shift, o]
      omega
    · have more : cut.start + total c.vms t ≤ load c a h cut.row := by
        simp only [load, Cut.row]
        apply Int.add_le_add_left
        apply total_le; intro v _
        simp only [t, change, shift, o, ↓reduceIte]
        split
        · exact Int.le_refl 0
        · split <;> split <;> omega
      have down : total c.vms t ≤ 0 := by
        rw [← total_zero c.vms]
        apply total_le; intro v _
        simp only [t, shift, o, ↓reduceIte]
        split
        · exact Int.le_refl 0
        · split <;> split <;> omega
      omega
  have s3 := step_mono lt sum
  have s4 : step cut.size cut.left (cut.limit - cut.start : Nat) = (cut.size - cut.left) * ((cut.limit - cut.start : Nat) / cut.size) := by
    have : ((cut.limit - cut.start : Nat) : Int) % cut.size = cut.left := by simp only [Cut.left]; omega
    simp only [step, this]; omega
  rw [step_whole lt] at s2
  omega

theorem fit_le (g : Guest) (k h : Nat) : g.fit c a k h ≤ g.most h ∧ ∀ cut ∈ c.cuts h, cut.guest = k → g.fit c a k h ≤ room c a h cut := by
  simp only [Guest.fit]
  induction c.cuts h with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    constructor
    · split
      · have := ih.1; omega
      · exact ih.1
    · intro cut hc hk
      rcases List.mem_cons.1 hc with rfl | hc
      · simp only [hk, ↓reduceIte]; omega
      · have := ih.2 cut hc hk
        split <;> omega

/-- Room for guests is worth at least what its prices say. -/
theorem guest_bound (g : Guest) (k : Nat) (good : g.ok c k = true) (sizes : ∀ h ∈ List.range c.hosts, ∀ cut ∈ c.cuts h, 0 < cut.size) (plan : Plan c a) :
    (total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = k then
        cut.base (g.most h) + cut.price * total c.vms (fun v => shift c a h v (cut.come v) (cut.go v)) else 0)
      - (g.extra : Int) * ((total (List.range c.hosts) fun h => (g.most h : Int)) - g.keep) ≤ c.scale * g.score c a k := by
  simp only [Guest.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
  obtain ⟨each, small⟩ := good
  have row_le : ∀ h ∈ List.range c.hosts, (total (c.cuts h) fun cut => if cut.guest = k then
        cut.base (g.most h) + cut.price * total c.vms (fun v => shift c a h v (cut.come v) (cut.go v)) else 0)
      ≤ (c.scale * g.weight + g.extra) * (g.most h - g.fit c a k h) := by
    intro h hh
    have fit := fit_le c a g k h
    refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_right (each h hh) (by have := fit.1; omega))
    rw [Int.mul_comm, ← total_mul]
    apply total_le; intro cut hc
    by_cases e : cut.guest = k
    · have pos := sizes h hh cut hc
      have lt : cut.left < cut.size := Nat.mod_lt _ pos
      have r1 := room_le c a h cut pos (plan.stays h (List.mem_range.1 hh) cut hc)
      have r2 := Int.mul_le_mul_of_nonneg_left (fit.2 cut hc e) (show (0 : Int) ≤ cut.size - cut.left by omega)
      simp only [e, ↓reduceIte, Cut.base]
      rw [← Int.mul_add, Int.mul_comm ((g.most h : Int) - _), Int.mul_assoc]
      apply Int.mul_le_mul_of_nonneg_left _ (by omega)
      simp only [Int.mul_sub] at *; omega
    · simp [e]
  have all := total_le row_le
  rw [total_mul, total_sub] at all
  have k1 := Int.mul_le_mul_of_nonneg_right (show (g.extra : Int) ≤ c.scale * g.short by exact_mod_cast small)
    (show 0 ≤ max 0 ((g.keep : Int) - total (List.range c.hosts) (g.fit c a k)) by omega)
  have k2 := Int.mul_le_mul_of_nonneg_left (show (g.keep : Int) - total (List.range c.hosts) (g.fit c a k) ≤ max 0 ((g.keep : Int) - total (List.range c.hosts) (g.fit c a k)) by omega)
    (show (0 : Int) ≤ g.extra by omega)
  simp only [Guest.score, total_sub]
  rw [Int.mul_add (c.scale : Int), ← Int.mul_assoc, ← Int.mul_assoc]
  simp only [Int.add_mul, Int.mul_sub] at *
  omega

/-- A move costs what its place asks, less what its host saves. -/
theorem moved {β : Type} (l : Nat → List β) (p come go : β → Int) (v : Nat) (e : a v ≠ c.home v) (lt : a v < c.hosts)
    (p1 : ∀ h < c.hosts, ∀ x ∈ l h, 0 ≤ p x * come x) (p2 : 0 ≤ total (l (c.home v)) fun x => p x * go x) :
    (total (l (a v)) fun x => p x * come x) - (total (l (c.home v)) fun x => p x * go x)
      ≤ total (List.range c.hosts) fun h => total (l h) fun x => p x * shift c a h v (come x) (go x) := by
  have split : (total (List.range c.hosts) fun h => total (l h) fun x => p x * shift c a h v (come x) (go x))
      = (total (List.range c.hosts) fun h => if a v = h then total (l h) fun x => p x * come x else 0)
        - total (List.range c.hosts) fun h => if c.home v = h then total (l h) fun x => p x * go x else 0 := by
    rw [← total_sub]
    apply total_congr; intro h _
    have : (total (l h) fun x => p x * shift c a h v (come x) (go x))
        = (total (l h) fun x => if a v = h then p x * come x else 0) - total (l h) fun x => if c.home v = h then p x * go x else 0 := by
      rw [← total_sub]
      apply total_congr; intro x _
      simp only [shift, e, ↓reduceIte, Int.mul_sub]
      split <;> split <;> simp
    rw [this]
    by_cases x : a v = h <;> by_cases y : c.home v = h <;> simp only [x, y, ↓reduceIte, total_zero]
  have up := le_total (l := List.range c.hosts) (f := fun h => if a v = h then total (l h) fun x => p x * come x else 0) (fun h hh => by
    split
    · exact total_nonneg (p1 h (List.mem_range.1 hh))
    · exact Int.le_refl 0) (List.mem_range.2 lt)
  have down := total_one (l := List.range c.hosts) List.nodup_range (c.home v) (fun h => total (l h) fun x => p x * go x) p2
  simp only [↓reduceIte] at up
  rw [split]; omega

/-- No plan scores below the bound. Both are in the units of the certificate. -/
theorem no_better (good : ok c = true) (plan : Plan c a) : bound c ≤ c.scale * score c a := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨guests, sized⟩, single⟩, ⟨⟨goals, known⟩, once⟩, inside⟩ := good
  have sizes : ∀ h ∈ (List.range c.hosts), ∀ cut ∈ c.cuts h, 0 < cut.size := fun h hh cut hc => (sized h hh cut hc).1
  -- All prices together, and the limits.
  have g1 : (total c.goals fun g => (total (List.range c.hosts) fun h => total (c.rows h) fun row => if row.goal = some g.1 then worth row * load c a h row else 0)
      - (total (List.range c.hosts) fun h => (g.2.second h : Int) * (g.2.target.getD 0 : Nat))) ≤ c.scale * total c.goals fun g => g.2.score c a g.1 := by
    rw [← total_mul]
    exact total_le fun g hg => goal_bound c a g.2 g.1 (goals g hg)
  rw [total_sub, total_swap] at g1
  have g2 : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * load c a h row - if row.goal = none then (row.price : Int) * row.limit else 0)
      ≤ total (List.range c.hosts) fun h => total c.goals fun g => total (c.rows h) fun row => if row.goal = some g.1 then worth row * load c a h row else 0 := by
    apply total_le
    intro h hh
    rw [total_swap]
    apply total_le
    intro row hr
    have fit := plan.fits h (List.mem_range.1 hh) row hr
    have kn := known h hh row hr
    cases e : row.goal with
    | none =>
      simp only [e] at kn
      have f1 : row.factor = 1 := by simpa using kn
      have := Int.mul_le_mul_of_nonneg_left (fit e) (show (0 : Int) ≤ row.price by omega)
      simp only [worth, f1, reduceCtorEq, ↓reduceIte, total_zero]
      simp only [Int.natCast_one, Int.mul_one]; omega
    | some k =>
      simp only [e] at kn
      rw [pick once k kn]
      simp
  -- What the moves change.
  have g3 : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * load c a h row - if row.goal = none then (row.price : Int) * row.limit else 0)
      = (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * row.start - if row.goal = none then (row.price : Int) * row.limit else 0)
        + total c.vms fun v => total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row := by
    rw [total_swap c.vms, ← total_add]
    apply total_congr
    intro h _
    rw [total_swap c.vms, ← total_add]
    apply total_congr
    intro row _
    rw [total_mul, load, Int.mul_add]; omega
  have e1 : (total c.guests fun g => (total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = g.1 then
        cut.base (g.2.most h) + cut.price * total c.vms (fun v => shift c a h v (cut.come v) (cut.go v)) else 0)
      - (g.2.extra : Int) * ((total (List.range c.hosts) fun h => (g.2.most h : Int)) - g.2.keep)) ≤ c.scale * total c.guests fun g => g.2.score c a g.1 := by
    rw [← total_mul]
    exact total_le fun g hg => guest_bound c a g.2 g.1 (guests g hg) sizes plan
  rw [total_sub] at e1
  have e2 : (total c.guests fun g => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = g.1 then
        cut.base (g.2.most h) + cut.price * total c.vms (fun v => shift c a h v (cut.come v) (cut.go v)) else 0)
      = (total c.guests fun g => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = g.1 then cut.base (g.2.most h) else 0)
        + total c.vms fun v => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => cut.price * shift c a h v (cut.come v) (cut.go v) := by
    have x1 : (total c.vms fun v => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => cut.price * shift c a h v (cut.come v) (cut.go v))
        = total c.guests fun g => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => if cut.guest = g.1 then
          (cut.price : Int) * total c.vms (fun v => shift c a h v (cut.come v) (cut.go v)) else 0 := by
      rw [total_swap c.vms, total_swap c.guests]
      apply total_congr; intro h hh
      rw [total_swap c.vms, total_swap c.guests]
      apply total_congr; intro cut hc
      rw [total_mul]
      have := pick single cut.guest (sized h hh cut hc).2 ((cut.price : Int) * total c.vms fun v => shift c a h v (cut.come v) (cut.go v))
      simp only [Option.some.injEq] at this
      exact this.symm
    rw [x1, ← total_add]
    apply total_congr; intro g _
    rw [← total_add]
    apply total_congr; intro h _
    rw [← total_add]
    apply total_congr; intro cut _
    split <;> simp
  have g4 : (total c.vms fun v => (if a v = c.home v then 0 else -(c.least : Int)) - beyond c v)
      ≤ (total c.vms fun v => total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row)
        + (total c.vms fun v => total (List.range c.hosts) fun h => total (c.cuts h) fun cut => cut.price * shift c a h v (cut.come v) (cut.go v))
        + c.scale * total c.vms fun v => if a v = c.home v then 0 else (c.cost v : Int) := by
    rw [← total_mul, ← total_add, ← total_add]
    apply total_le
    intro v hv
    have pos : 0 ≤ beyond c v := top_nonneg _ _
    by_cases e : a v = c.home v
    · have x1 : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row) = 0 := by
        refine (total_congr fun h _ => ?_).trans (total_zero (List.range c.hosts))
        refine (total_congr fun row _ => ?_).trans (total_zero (c.rows h))
        simp [change, e]
      have x2 : (total (List.range c.hosts) fun h => total (c.cuts h) fun cut => (cut.price : Int) * shift c a h v (cut.come v) (cut.go v)) = 0 := by
        refine (total_congr fun h _ => ?_).trans (total_zero (List.range c.hosts))
        refine (total_congr fun cut _ => ?_).trans (total_zero (c.cuts h))
        simp [shift, e]
      simp only [x1, x2, e, ↓reduceIte]; omega
    · have mem := (plan.goes v hv).resolve_left e
      have lt := inside v hv (a v) mem
      have win := le_top (f := fun h => here c v - c.scale * c.cost v - c.least - there c v h) mem
      have m1 := moved c a c.rows worth (fun row => row.add v) (fun row => row.sub v) v e lt
        (fun h _ row _ => Int.mul_nonneg (worth_nonneg row) (by omega)) (total_nonneg fun row _ => Int.mul_nonneg (worth_nonneg row) (by omega))
      have m2 := moved c a c.cuts (fun cut => (cut.price : Int)) (fun cut => cut.come v) (fun cut => cut.go v) v e lt
        (fun h hh cut hc => Int.mul_nonneg (by omega) (come_nonneg cut (sizes h (List.mem_range.2 hh) cut hc) v)) (by
          by_cases hh : c.home v < c.hosts
          · exact total_nonneg fun cut hc => Int.mul_nonneg (by omega) (go_nonneg cut (sizes _ (List.mem_range.2 hh) cut hc) v)
          · exact total_nonneg fun cut _ => Int.mul_nonneg (by omega) (by
              by_cases z : 0 < cut.size
              · exact go_nonneg cut z v
              · have z : cut.size = 0 := by omega
                simp only [Cut.go, step, Cut.left, z]; simp; omega))
      have : here c v = (total (c.rows (c.home v)) fun row => worth row * row.sub v) + total (c.cuts (c.home v)) fun cut => cut.price * cut.go v := rfl
      have : there c v (a v) = (total (c.rows (a v)) fun row => worth row * row.add v) + total (c.cuts (a v)) fun cut => cut.price * cut.come v := rfl
      have : beyond c v = top (c.may v) fun h => here c v - c.scale * c.cost v - c.least - there c v h := rfl
      have same : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row)
          = total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * shift c a h v (row.add v) (row.sub v) := rfl
      simp only [e, ↓reduceIte]
      rw [same]; omega
  have g5 : (total c.vms fun v => (if a v = c.home v then 0 else -(c.least : Int)) - beyond c v)
      = -(c.least * total c.vms fun v => if a v = c.home v then 0 else 1) - total c.vms (beyond c) := by
    rw [total_sub]
    have : (total c.vms fun v => if a v = c.home v then 0 else -(c.least : Int)) = -(c.least : Int) * total c.vms fun v => if a v = c.home v then 0 else 1 := by
      rw [← total_mul]
      exact total_congr fun v _ => by split <;> simp
    rw [this, Int.neg_mul]
  have g6 := Int.mul_le_mul_of_nonneg_left plan.few (show (0 : Int) ≤ c.least by omega)
  rw [Int.mul_comm (c.least : Int) c.most] at g6
  simp only [bound, score, Int.mul_add]
  omega

end Relaxed
