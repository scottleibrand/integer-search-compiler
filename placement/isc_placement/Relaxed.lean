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

def score : Int := (total c.goals fun g => g.2.score c a g.1) + total c.vms fun v => if a v = c.home v then 0 else (c.cost v : Int)

/-- Every VM stays or goes where it may, there are at most so many moves, and every limit holds at the end. -/
structure Plan : Prop where
  goes : ∀ v ∈ c.vms, a v = c.home v ∨ a v ∈ c.may v
  few : (total c.vms fun v => if a v = c.home v then 0 else 1) ≤ c.most
  fits : ∀ h < c.hosts, ∀ row ∈ c.rows h, row.goal = none → load c a h row ≤ row.limit

def worth (row : Row) : Int := row.price * row.factor

def there (v h : Nat) : Int := total (c.rows h) fun row => worth row * row.add v
def here (v : Nat) : Int := total (c.rows (c.home v)) fun row => worth row * row.sub v

/-- What a VM can win beyond `least`. -/
def beyond (v : Nat) : Int :=
  let own := here c v - c.scale * c.cost v - c.least
  top (c.may v) fun h => own - there c v h

def paid (k h : Nat) : Int := total (c.rows h) fun row => if row.goal = some k then (row.price : Int) else 0

def Goal.ok (g : Goal) (k : Nat) : Bool :=
  (List.range c.hosts).all (fun h => decide (paid c k h ≤ g.first h + g.second h) && decide (g.second h ≤ c.scale * g.weight) && (g.target.isSome || g.second h == 0)) &&
  decide (total (List.range c.hosts) (fun h => (g.first h : Int)) ≤ c.scale * g.weight)

def ok : Bool :=
  c.goals.all (fun g => g.2.ok c g.1) &&
  (List.range c.hosts).all (fun h => (c.rows h).all fun row => match row.goal with
    | none => row.factor == 1
    | some k => c.goals.any fun g => g.1 == k) &&
  decide (c.goals.map (·.1)).Nodup &&
  c.vms.all (fun v => (c.may v).all fun h => decide (h < c.hosts))

def bound : Int :=
  (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * row.start - if row.goal = none then (row.price : Int) * row.limit else 0)
  - (total c.goals fun g => total (List.range c.hosts) fun h => (g.2.second h : Int) * (g.2.target.getD 0 : Nat))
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

theorem pick {l : List (Nat × Goal)} (once : (l.map (·.1)).Nodup) (k : Nat) (hk : l.any (fun g => g.1 == k) = true) (x : Int) :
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

/-- No plan scores below the bound. Both are in the units of the certificate. -/
theorem no_better (good : ok c = true) (plan : Plan c a) : bound c ≤ c.scale * score c a := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
  obtain ⟨⟨⟨goals, known⟩, once⟩, inside⟩ := good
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
  have g4 : (total c.vms fun v => (if a v = c.home v then 0 else -(c.least : Int)) - beyond c v)
      ≤ (total c.vms fun v => total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row)
        + c.scale * total c.vms fun v => if a v = c.home v then 0 else (c.cost v : Int) := by
    rw [← total_mul, ← total_add]
    apply total_le
    intro v hv
    have pos : 0 ≤ beyond c v := top_nonneg _ _
    by_cases e : a v = c.home v
    · have : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row) = 0 := by
        rw [← total_zero (List.range c.hosts)]
        apply total_congr; intro h _
        rw [← total_zero (c.rows h)]
        apply total_congr; intro row _
        simp [change, e]
      simp only [this, e, ↓reduceIte]; omega
    · have mem := (plan.goes v hv).resolve_left e
      have lt := inside v hv (a v) mem
      have win := le_top (f := fun h => here c v - c.scale * c.cost v - c.least - there c v h) mem
      have split : (total (List.range c.hosts) fun h => total (c.rows h) fun row => worth row * change c a h v row)
          = (total (List.range c.hosts) fun h => if a v = h then there c v h else 0)
            - total (List.range c.hosts) fun h => if c.home v = h then (total (c.rows h) fun row => worth row * row.sub v) else 0 := by
        rw [← total_sub]
        apply total_congr; intro h _
        have : (total (c.rows h) fun row => worth row * change c a h v row)
            = (total (c.rows h) fun row => if a v = h then worth row * row.add v else 0)
              - total (c.rows h) fun row => if c.home v = h then worth row * row.sub v else 0 := by
          rw [← total_sub]
          apply total_congr; intro row _
          simp only [change, e, ↓reduceIte, Int.mul_sub]
          split <;> split <;> simp
        rw [this]
        by_cases x : a v = h <;> by_cases y : c.home v = h <;> simp only [x, y, ↓reduceIte, total_zero, there]
      have up : there c v (a v) ≤ total (List.range c.hosts) fun h => if a v = h then there c v h else 0 := by
        have := le_total (l := (List.range c.hosts)) (f := fun h => if a v = h then there c v h else 0) (fun h _ => by
          split
          · exact total_nonneg fun row _ => Int.mul_nonneg (worth_nonneg row) (by omega)
          · exact Int.le_refl 0) (List.mem_range.2 lt)
        simpa using this
      have down := total_one (l := (List.range c.hosts)) List.nodup_range (c.home v) (fun h => total (c.rows h) fun row => worth row * row.sub v)
        (total_nonneg fun row _ => Int.mul_nonneg (worth_nonneg row) (by omega))
      have : here c v = total (c.rows (c.home v)) fun row => worth row * row.sub v := rfl
      have : beyond c v = top (c.may v) fun h => here c v - c.scale * c.cost v - c.least - there c v h := rfl
      simp only [e, ↓reduceIte]
      rw [split]; omega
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
