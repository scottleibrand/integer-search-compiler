/-!
Pods that look for a node one at a time, in any order and wherever the scheduler puts each: none gets stuck.

The certificate is a price per resource. To close a node to a pod, others have to take what it has left, and that costs more in total than
all of them have. Rules between pods, to be apart or to be spread, can close some domains too, and `most` bounds what those are worth.
-/
namespace AnyOrder

def total (l : List α) (f : α → Nat) : Nat := (l.map f).sum

/-- A domain, such as a zone, takes the pod while it has few enough pods of some kind. To be apart from them is the case `fixed` with slack 1. -/
structure Rule where
  /-- The domain of each node. -/
  domain : Nat → Nat
  /-- Pods of that kind that still look for a node. -/
  foes : List Nat
  domains : List Nat
  /-- How many of that kind each domain has already. -/
  now : Nat → Nat
  /-- The domain has to have fewer than this. Or, if not fixed, fewer than this more than every domain. -/
  slack : Nat
  fixed : Bool
  -- The rest is for the proof.
  start : Nat
  levels : List Nat
  most : Nat

structure Problem where
  /-- What each node has left of each resource, and what each pod needs. -/
  free : Nat → Nat → Nat
  need : Nat → Nat → Nat
  pods : List Nat
  resources : List Nat

/-- What the pods that already have a node take there. `at_ q` is the node of pod q, if it has one yet. -/
def Problem.load (c : Problem) (at_ : Nat → Option Nat) (h r : Nat) : Nat :=
  total c.pods fun q => if at_ q = some h then c.need q r else 0

/-- How many of the pods landed in domain d. -/
def Rule.hit (rule : Rule) (at_ : Nat → Option Nat) (d : Nat) : Nat :=
  total rule.foes fun q => if (at_ q).map rule.domain = some d then 1 else 0

def Rule.Takes (rule : Rule) (at_ : Nat → Option Nat) (d : Nat) : Prop :=
  if rule.fixed then rule.now d + rule.hit at_ d < rule.slack
  else ∀ g ∈ rule.domains, rule.now d + rule.hit at_ d < rule.now g + rule.hit at_ g + rule.slack

/-- The node takes the pod: there is room, and the domain of the node takes it by every rule. -/
def Problem.Accepts (c : Problem) (at_ : Nat → Option Nat) (p h : Nat) (rules : List Rule) : Prop :=
  (∀ r ∈ c.resources, c.need p r = 0 ∨ c.load at_ h r + c.need p r ≤ c.free h r) ∧
  ∀ rule ∈ rules, rule.Takes at_ (rule.domain h)

/-- The least that others pay to close node h to pod p. Zero if it is closed from the start. -/
def Problem.worth (c : Problem) (price : Nat → Nat) (p h : Nat) : Nat :=
  c.resources.foldr (fun r x => if c.need p r = 0 then x else min (price r * (c.free h r + 1 - c.need p r)) x)
    (total c.resources fun r => price r * (c.free h r + 1))

def least (l : List Nat) (f : Nat → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: l => l.foldr (fun y m => min (f y) m) (f x)

/-- What a domain needs at least, if every domain has `low` of the pods. -/
def Rule.base (rule : Rule) (low d : Nat) : Nat := if rule.fixed then 0 else low - rule.now d

/-- The most that the closed domains are worth when the lowest domain has `low`. That domain is not closed. -/
def Rule.closedAt (rule : Rule) (sum : Nat → Nat) (low level : Nat) : Nat :=
  let left := fun d => sum d - (low + rule.slack - rule.now d - rule.base low d) * level
  (rule.foes.length - total rule.domains (rule.base low)) * level + total rule.domains left -
    if rule.fixed then 0 else least (rule.domains.filter fun d => decide (rule.now d ≤ low)) left

def Rule.check (rule : Rule) (sum : Nat → Nat) : Bool :=
  decide rule.domains.Nodup &&
  if rule.fixed then decide (rule.closedAt sum 0 (rule.levels.getD 0 0) ≤ rule.most)
  else decide (0 < rule.slack) && rule.domains.all (fun d => decide (rule.start ≤ rule.now d)) && rule.domains.any (fun d => decide (rule.now d ≤ rule.start)) &&
    (List.range (rule.foes.length + 1)).all fun i => decide (rule.foes.length < total rule.domains (rule.base (rule.start + i)) ∨
      rule.closedAt sum (rule.start + i) (rule.levels.getD i 0) ≤ rule.most)

/-- What the nodes of a domain are worth. -/
def Problem.sum (c : Problem) (price : Nat → Nat) (p : Nat) (nodes : List Nat) (rule : Rule) (d : Nat) : Nat :=
  total nodes fun h => if rule.domain h = d then c.worth price p h else 0

def Problem.check (c : Problem) (price : Nat → Nat) (p : Nat) (nodes : List Nat) (rules : List Rule) : Bool :=
  decide nodes.Nodup && rules.all (fun rule => rule.check (c.sum price p nodes rule) && nodes.all fun h => rule.domains.contains (rule.domain h)) &&
  decide ((total c.pods fun q => if q = p then 0 else total c.resources fun r => price r * c.need q r) +
    total rules (fun rule => rule.most) < total nodes (c.worth price p))

theorem total_le {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem same {l : List α} {f g : α → Nat} (h : ∀ x, f x = g x) : total l f = total l g := by
  rw [funext h]

theorem total_add (l : List α) (f g : α → Nat) : total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem total_zero (l : List α) : total l (fun _ => 0) = 0 := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons] at *; omega

theorem total_mul (l : List α) (k : Nat) (f : α → Nat) : total l (fun x => k * f x) = k * total l f := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *; omega

theorem total_const (l : List α) (k : Nat) : total l (fun _ => k) = l.length * k := by
  induction l with
  | nil => simp [total]
  | cons x l ih => simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul] at *; omega

theorem total_swap (l : List α) (m : List β) (f : α → β → Nat) :
    total l (fun x => total m (f x)) = total m fun y => total l fun x => f x y := by
  induction l with
  | nil => simp only [total, List.map_nil, List.sum_nil]; exact (total_zero m).symm
  | cons x l ih =>
    have := total_add m (f x) (fun y => total l fun x => f x y)
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem le_total {l : List α} {x : α} (h : x ∈ l) (f : α → Nat) : f x ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- One place at most counts. -/
theorem once {l : List Nat} (h : l.Nodup) (x : Option Nat) (k : Nat) : total l (fun y => if x = some y then k else 0) ≤ k := by
  induction l with
  | nil => simp [total]
  | cons y l ih =>
    have ⟨hy, hl⟩ := List.nodup_cons.mp h
    by_cases hx : x = some y
    · have : total l (fun z => if x = some z then k else 0) ≤ total l fun _ => 0 := total_le fun z hz => by
        have : x ≠ some z := by rw [hx]; intro e; cases e; exact hy hz
        simp [this]
      rw [total_zero] at this
      simp only [total, List.map_cons, List.sum_cons, hx] at *
      simp at *; omega
    · have := ih hl
      simp only [total, List.map_cons, List.sum_cons, hx] at *
      simpa using this

theorem worth_le (c : Problem) (price : Nat → Nat) (p h : Nat) {r : Nat} (hr : r ∈ c.resources) (hn : c.need p r ≠ 0) :
    c.worth price p h ≤ price r * (c.free h r + 1 - c.need p r) := by
  unfold Problem.worth
  generalize (total c.resources fun r => price r * (c.free h r + 1)) = start
  revert hr
  generalize c.resources = l
  intro hr
  induction l with
  | nil => simp at hr
  | cons s l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | hr
    · simp only [hn, ↓reduceIte]; exact Nat.min_le_left _ _
    · have := ih hr
      split
      · exact this
      · exact Nat.le_trans (Nat.min_le_right _ _) this

theorem least_le {l : List Nat} {x : Nat} (h : x ∈ l) (f : Nat → Nat) : least l f ≤ f x := by
  cases l with
  | nil => simp at h
  | cons y l =>
    simp only [least]
    induction l with
    | nil => simp at h; simp [h]
    | cons z l ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih (by simp))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Nat.min_le_left _ _
        · exact Nat.le_trans (Nat.min_le_right _ _) (ih (by simp [h]))

theorem exists_least {l : List Nat} (h : l ≠ []) (f : Nat → Nat) : ∃ x ∈ l, ∀ y ∈ l, f x ≤ f y := by
  induction l with
  | nil => exact absurd rfl h
  | cons x l ih =>
    by_cases e : l = []
    · subst e; exact ⟨x, by simp, by simp⟩
    · obtain ⟨y, hy, hm⟩ := ih e
      by_cases c : f x ≤ f y
      · refine ⟨x, by simp, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Nat.le_refl _
        · exact Nat.le_trans c (hm z hz)
      · refine ⟨y, by simp [hy], fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact hm z hz

/-- Leave one element out. -/
theorem total_except {l : List Nat} {x : Nat} (h : x ∈ l) (f : Nat → Nat) : total l (fun y => if y = x then 0 else f y) + f x ≤ total l f := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    have drop : total l (fun y => if y = x then 0 else f y) ≤ total l f := total_le fun z _ => by split <;> omega
    simp only [total, List.map_cons, List.sum_cons] at *
    by_cases e : y = x
    · subst e; simp only [↓reduceIte]; omega
    · have := ih (by rcases List.mem_cons.mp h with rfl | h; exact absurd rfl e; exact h)
      simp only [e, ↓reduceIte]; omega

theorem hits_le (rule : Rule) (apart : rule.domains.Nodup) (at_ : Nat → Option Nat) : total rule.domains (rule.hit at_) ≤ rule.foes.length := by
  have : total rule.domains (rule.hit at_) = total rule.foes fun q => total rule.domains fun d => if (at_ q).map rule.domain = some d then 1 else 0 :=
    total_swap _ _ _
  rw [this]
  have := total_le (l := rule.foes) (g := fun _ => 1) fun q _ => once apart ((at_ q).map rule.domain) 1
  rw [total_const] at this
  omega

/-- The bound for one value of the lowest domain. `open_` is that domain. -/
theorem closed_le (rule : Rule) (sum : Nat → Nat) (at_ : Nat → Option Nat) (shut : Nat → Prop) [DecidablePred shut] (low level : Nat) (apart : rule.domains.Nodup)
    (has : ∀ d ∈ rule.domains, rule.base low d ≤ rule.hit at_ d)
    (costs : ∀ d ∈ rule.domains, shut d → low + rule.slack ≤ rule.now d + rule.hit at_ d)
    (one : rule.fixed = false → ∃ d ∈ rule.domains, rule.now d ≤ low ∧ ¬ shut d) :
    total rule.domains (fun d => if shut d then sum d else 0) ≤ rule.closedAt sum low level := by
  let left := fun d => sum d - (low + rule.slack - rule.now d - rule.base low d) * level
  have hits := hits_le rule apart at_
  have split : total rule.domains (fun d => rule.hit at_ d - rule.base low d) + total rule.domains (rule.base low) = total rule.domains (rule.hit at_) := by
    rw [← total_add]
    have a : total rule.domains (fun d => rule.hit at_ d - rule.base low d + rule.base low d) ≤ total rule.domains (rule.hit at_) :=
      total_le fun d hd => by have := has d hd; omega
    have b : total rule.domains (rule.hit at_) ≤ total rule.domains (fun d => rule.hit at_ d - rule.base low d + rule.base low d) :=
      total_le fun d hd => by omega
    omega
  have paid : total rule.domains (fun d => (rule.hit at_ d - rule.base low d) * level) ≤ (rule.foes.length - total rule.domains (rule.base low)) * level := by
    have : total rule.domains (fun d => (rule.hit at_ d - rule.base low d) * level) = level * total rule.domains (fun d => rule.hit at_ d - rule.base low d) := by
      rw [← total_mul]; exact same fun d => Nat.mul_comm _ _
    rw [this, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have each : ∀ d ∈ rule.domains, shut d → sum d ≤ (rule.hit at_ d - rule.base low d) * level + left d := by
    intro d hd hs
    have a := costs d hd hs
    have b : (low + rule.slack - rule.now d - rule.base low d) * level ≤ (rule.hit at_ d - rule.base low d) * level := Nat.mul_le_mul_right _ (by omega)
    show _ ≤ _ + (sum d - _)
    omega
  show _ ≤ (rule.foes.length - total rule.domains (rule.base low)) * level + total rule.domains left -
    if rule.fixed then 0 else least (rule.domains.filter fun d => decide (rule.now d ≤ low)) left
  by_cases fix : rule.fixed = true
  · have : total rule.domains (fun d => if shut d then sum d else 0) ≤ total rule.domains fun d => (rule.hit at_ d - rule.base low d) * level + left d :=
      total_le fun d hd => by
        split
        · exact each d hd ‹_›
        · omega
    rw [total_add] at this
    simp only [fix, ↓reduceIte]
    omega
  · obtain ⟨o, ho, few, free⟩ := one (by simpa using fix)
    have : total rule.domains (fun d => if shut d then sum d else 0) ≤
        total rule.domains fun d => (rule.hit at_ d - rule.base low d) * level + if d = o then 0 else left d :=
      total_le fun d hd => by
        by_cases e : d = o
        · subst e; simp [free]
        · simp only [e, ↓reduceIte]
          split
          · exact each d hd ‹_›
          · omega
    rw [total_add] at this
    have a := total_except ho left
    have b := least_le (l := rule.domains.filter fun d => decide (rule.now d ≤ low)) (x := o) (by simp [ho, few]) left
    simp only [fix]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega

theorem rule_le (rule : Rule) (sum : Nat → Nat) (at_ : Nat → Option Nat) [DecidablePred fun d => ¬ rule.Takes at_ d] (ok : rule.check sum = true) :
    total rule.domains (fun d => if ¬ rule.Takes at_ d then sum d else 0) ≤ rule.most := by
  simp only [Rule.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨apart, ok⟩ := ok
  by_cases fix : rule.fixed = true
  · simp only [fix, ↓reduceIte, decide_eq_true_eq] at ok
    refine Nat.le_trans (closed_le rule sum at_ (fun d => ¬ rule.Takes at_ d) 0 _ apart (fun d _ => by simp [Rule.base, fix]) (fun d _ hs => ?_) (by simp [fix])) ok
    simp only [Rule.Takes, fix, ↓reduceIte] at hs
    omega
  · simp only [fix, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range] at ok
    obtain ⟨⟨⟨pos, above⟩, ⟨d0, h0, below⟩⟩, cases_⟩ := ok
    obtain ⟨o, ho, lowest⟩ := exists_least (List.ne_nil_of_mem h0) fun d => rule.now d + rule.hit at_ d
    have hits := hits_le rule apart at_
    have h1 := le_total h0 (rule.hit at_)
    have h2 := lowest d0 h0
    have h3 := above o ho
    have has : ∀ d ∈ rule.domains, rule.base (rule.now o + rule.hit at_ o) d ≤ rule.hit at_ d := fun d hd => by
      have := lowest d hd
      simp only [Rule.base, fix, Bool.false_eq_true, ↓reduceIte] at *
      omega
    have need := total_le has
    have e : rule.start + (rule.now o + rule.hit at_ o - rule.start) = rule.now o + rule.hit at_ o := by omega
    have := cases_ (rule.now o + rule.hit at_ o - rule.start) (by omega)
    rw [e] at this
    refine Nat.le_trans (closed_le rule sum at_ (fun d => ¬ rule.Takes at_ d) (rule.now o + rule.hit at_ o) _ apart has (fun d _ hs => ?_)
      (fun _ => ⟨o, ho, by omega, ?_⟩)) (this.resolve_left (by omega))
    · simp only [Rule.Takes, fix, Bool.false_eq_true, ↓reduceIte, Classical.not_forall] at hs
      obtain ⟨g, hg, hs⟩ := hs
      have := lowest g hg
      omega
    · simp only [Rule.Takes, fix, Bool.false_eq_true, ↓reduceIte, Classical.not_not]
      intro g hg
      have := lowest g hg
      omega

/-- Whatever nodes the other pods got, in any order: some node still takes p. -/
theorem never_stuck (c : Problem) (price : Nat → Nat) (p : Nat) (nodes : List Nat) (rules : List Rule)
    (ok : c.check price p nodes rules = true) (at_ : Nat → Option Nat) (waits : at_ p = none) :
    ∃ h ∈ nodes, c.Accepts at_ p h rules := by
  classical
  simp only [Problem.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  obtain ⟨⟨distinct, zones⟩, enough⟩ := ok
  refine Classical.byContradiction fun none_ => ?_
  let paid := fun h => total c.resources fun r => price r * c.load at_ h r
  let shut := fun h => total rules fun rule => if ¬ rule.Takes at_ (rule.domain h) then c.worth price p h else 0
  -- Every node is closed by load or by a rule.
  have each : ∀ h ∈ nodes, c.worth price p h ≤ paid h + shut h := by
    intro h hh
    by_cases room : ∀ r ∈ c.resources, c.need p r = 0 ∨ c.load at_ h r + c.need p r ≤ c.free h r
    · have : ¬ ∀ rule ∈ rules, rule.Takes at_ (rule.domain h) := fun free => none_ ⟨h, hh, room, free⟩
      simp only [Classical.not_forall] at this
      obtain ⟨rule, hrule, no⟩ := this
      have := le_total hrule fun rule => if ¬ rule.Takes at_ (rule.domain h) then c.worth price p h else 0
      simp only [no, not_false_eq_true, ↓reduceIte] at this
      exact Nat.le_trans this (Nat.le_add_left _ _)
    · simp only [Classical.not_forall, not_or] at room
      obtain ⟨r, hr, hn, full⟩ := room
      have a := worth_le c price p h hr hn
      have b : price r * (c.free h r + 1 - c.need p r) ≤ price r * c.load at_ h r := Nat.mul_le_mul_left _ (by omega)
      have d := le_total hr fun r => price r * c.load at_ h r
      exact Nat.le_trans (Nat.le_trans a b) (Nat.le_trans d (Nat.le_add_right _ _))
  -- The other pods pay for the load once each.
  have bill : total nodes paid ≤ total c.pods fun q => if q = p then 0 else total c.resources fun r => price r * c.need q r := by
    have e : total nodes paid = total nodes fun h => total c.pods fun q =>
        if at_ q = some h then total c.resources (fun r => price r * c.need q r) else 0 := by
      refine same fun h => ?_
      show (total c.resources fun r => price r * total c.pods _) = _
      simp only [← total_mul]
      rw [total_swap]
      refine same fun q => ?_
      split
      · rfl
      · simp [total_zero]
    rw [e, total_swap]
    refine total_le fun q _ => ?_
    by_cases hq : q = p
    · subst hq; simp [waits, total_zero]
    · simp only [hq, ↓reduceIte]; exact once distinct _ _
  have rule_bill : total nodes shut ≤ total rules fun rule => rule.most := by
    show total nodes (fun h => total rules _) ≤ _
    rw [total_swap]
    refine total_le fun rule hrule => ?_
    have ⟨fine, known⟩ := zones rule hrule
    refine Nat.le_trans ?_ (rule_le rule (c.sum price p nodes rule) at_ fine)
    have : (total rule.domains fun d => if ¬ rule.Takes at_ d then c.sum price p nodes rule d else 0) =
        total nodes fun h => total rule.domains fun d => if ¬ rule.Takes at_ d then if rule.domain h = d then c.worth price p h else 0 else 0 := by
      rw [total_swap]
      refine same fun d => ?_
      split
      · rfl
      · simp [total_zero]
    rw [this]
    refine total_le fun h hh => ?_
    have mem : rule.domain h ∈ rule.domains := by simpa using known h hh
    have := le_total mem fun d => if ¬ rule.Takes at_ d then if rule.domain h = d then c.worth price p h else 0 else 0
    simpa using this
  have := total_le each
  rw [total_add] at this
  omega

end AnyOrder
