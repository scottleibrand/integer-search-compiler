import Std

namespace Placement
-- Positive host IDs. Zero denotes an absent source or destination.
structure VM where
  src : Nat
  dst : Nat
  allowed : List Nat
  before : List Nat
  quantities : List Nat
  cost : Nat
  optional : Bool
  pool : Nat

structure Limit where
  host : Nat
  dim : Nat
  cap : Nat
  physical : Bool
  selected : Bool
  sticky : Bool

structure Pool where
  id : Nat
  remove : Nat

inductive Step where
  | put (vm host : Nat)
  | swap (a b : Nat)

structure Trace where
  steps : List Step
  moves : Nat
  cost : Nat

structure Case where
  online : List Nat
  retired : List Nat
  remove : Nat
  jobs : List VM
  apart : List (Nat × Nat)
  limits : List Limit
  noWorse : Bool
  maxMoves : Option Nat
  forbidden : List (List (Nat × Nat))
  pools : List Pool
  changedOnly : Bool
  trace : Option Trace

def qty (x : VM) (l : Limit) : Nat := x.quantities[l.dim]?.getD 0
def initial (x : VM) (l : Limit) : Nat := x.before[l.dim]?.getD 0

def start (c : Case) (l : Limit) : Nat :=
  (c.jobs.map fun x => if x.src = l.host then initial x l else 0).sum

def moved (c : Case) : List VM :=
  c.jobs.filter fun x => x.src != 0 && x.dst != 0 && x.src != x.dst

def okHost (c : Case) (x : VM) (h : Nat) : Bool :=
  h != 0 && c.online.contains h && x.allowed.contains h && !c.retired.contains h

def validJob (c : Case) (x : VM) : Bool :=
  (!x.optional || (x.src == 0 && x.pool == 0)) &&
  (if x.dst == 0 then x.optional || (x.pool != 0 && x.src != 0)
   else okHost c x x.dst) &&
  (if x.pool == 0 then x.before == x.quantities
   else c.pools.any (fun p => p.id == x.pool))

-- Every survivor has the same share of each resource. Service quantities are unchanged.
def poolOK (c : Case) (p : Pool) : Bool :=
  let xs := c.jobs.filter fun x => x.pool == p.id
  let kept := xs.filter fun x => x.dst != 0
  p.id != 0 && kept.length != 0 && kept.length + p.remove == xs.length &&
    c.limits.all fun l =>
      if l.physical then
        let demand := (xs.map fun x => initial x l).sum
        kept.all fun x => qty x l * kept.length == demand
      else kept.all fun x => qty x l == initial x l

def separatedAt (a : List Nat) (p : Nat × Nat) : Bool :=
  a[p.1]?.getD 0 == 0 || a[p.1]? != a[p.2]?

def separated (c : Case) (p : Nat × Nat) : Bool :=
  let atEnd := c.jobs.map VM.dst
  let atStart := c.jobs.map VM.src
  separatedAt atEnd p ||
    (c.noWorse && atStart[p.1]? == atEnd[p.1]? && atStart[p.2]? == atEnd[p.2]?)

structure State where
  loc : List Nat
  arrivals : List (Nat × Nat)
  moves : Nat
  cost : Nat

def startState (c : Case) : State := ⟨c.jobs.map VM.src, [], 0, 0⟩

def load (c : Case) (s : State) (l : Limit) : Nat :=
  if l.sticky then
    if c.retired.contains l.host then 0 else
    start c l + (s.arrivals.map fun (v,h) =>
      if h == l.host then (c.jobs[v]?.map (fun x => qty x l)).getD 0 else 0).sum
  else
    ((c.jobs.zip s.loc).map fun (x,h) => if h == l.host then qty x l else 0).sum

def over (c : Case) (l : Limit) : Bool := c.noWorse && decide (l.cap < start c l)

def allowedArrival (c : Case) (next : State) (v h : Nat) : Bool :=
  match c.jobs[v]? with
  | none => false
  | some x =>
    okHost c x h &&
    c.limits.all (fun l => l.host != h || qty x l == 0 ||
      (!over c l && decide (load c next l ≤ l.cap))) &&
    c.apart.all (fun p => (p.1 != v && p.2 != v) || separatedAt next.loc p)

-- A swap tests both arrivals in the same simultaneous successor.
def arrive (c : Case) (s : State) (v h : Nat) : State :=
  let charge := s.loc[v]?.getD 0 != 0
  ⟨s.loc.set v h, (v,h)::s.arrivals, s.moves + (if charge then 1 else 0),
    s.cost + (if charge then (c.jobs[v]?.map VM.cost).getD 0 else 0)⟩

def step (c : Case) (s : State) : Step → Option State
  | .put v h =>
    let next := arrive c s v h
    if s.loc[v]? != some h && allowedArrival c next v h then some next else none
  | .swap v w =>
    let a := s.loc[v]?.getD 0
    let b := s.loc[w]?.getD 0
    let next := arrive c (arrive c s v b) w a
    if a != 0 && b != 0 && a != b && allowedArrival c next v b && allowedArrival c next w a
    then some next else none

def run (c : Case) (s : State) : List Step → Option State
  | [] => some s
  | op::ops => (step c s op).bind fun next => run c next ops

-- With no sequence, score only the direct final assignment.
def direct (c : Case) : State :=
  ⟨c.jobs.map VM.dst, c.jobs.zipIdx.filterMap (fun (x,v) =>
     if x.dst != 0 && x.src != x.dst then some (v,x.dst) else none),
    (moved c).length, ((moved c).map VM.cost).sum⟩

def finish (c : Case) : Option State :=
  match c.trace with
  | none => some (direct c)
  | some t => do
    guard c.pools.isEmpty
    let s ← run c (startState c) t.steps
    guard (s.loc == c.jobs.map VM.dst && s.moves == t.moves && s.cost == t.cost)
    pure s

def measured (c : Case) (s : State) (l : Limit) : Bool :=
  l.selected && (!c.changedOnly ||
    c.jobs.any (fun x => (x.src == l.host || x.dst == l.host) &&
      (x.src != x.dst || x.before != x.quantities)) ||
    c.limits.any (fun r => r.host == l.host && r.sticky && load c s r != start c r))

def Within (c : Case) (s : State) (l : Limit) : Prop :=
  if over c l && (!l.physical || l.cap != 0) then
    load c s l ≤ start c l ∧
    ∀ x ∈ c.jobs, x.dst = l.host → 0 < qty x l → x.src = l.host
  else load c s l ≤ l.cap

instance (c : Case) (s : State) (l : Limit) : Decidable (Within c s l) := by
  unfold Within
  split <;> infer_instance

def Fits (c : Case) (s : State) : Prop :=
  c.retired.Nodup ∧ c.retired.length = c.remove ∧
  (∀ h ∈ c.retired, h ∈ c.online) ∧
  (∀ x ∈ c.jobs, validJob c x = true) ∧
  (∀ p ∈ c.pools, poolOK c p = true) ∧
  (∀ p ∈ c.apart, separated c p = true) ∧
  (∀ l ∈ c.limits, Within c s l) ∧
  (∀ k ∈ c.maxMoves.toList, (moved c).length ≤ k ∧ s.moves ≤ k) ∧
  ∀ row ∈ c.forbidden, ∃ p ∈ row, (c.jobs[p.1]?.map VM.dst) ≠ some p.2

def Score (c : Case) (s : State) (moves num den cost : Nat) : Prop :=
  moves = (moved c).length ∧ cost = ((moved c).map VM.cost).sum ∧
  0 < den ∧
  (∀ l ∈ c.limits, measured c s l = true → load c s l * den ≤ l.cap * num) ∧
  (num = 0 ∨ ∃ l ∈ c.limits, measured c s l = true ∧ 0 < l.cap ∧
    load c s l * den = l.cap * num)

def accept (c : Case) (moves num den cost : Nat) : Bool :=
  (finish c).any fun s =>
    decide c.retired.Nodup && c.retired.length == c.remove &&
    c.retired.all (fun h => c.online.contains h) &&
    c.jobs.all (validJob c) && c.pools.all (poolOK c) && c.apart.all (separated c) &&
    c.limits.all (fun l => decide (Within c s l)) &&
    c.maxMoves.toList.all (fun k => decide ((moved c).length ≤ k ∧ s.moves ≤ k)) &&
    c.forbidden.all (fun row => row.any fun p => c.jobs[p.1]?.map VM.dst != some p.2) &&
    moves == (moved c).length && cost == ((moved c).map VM.cost).sum &&
    decide (0 < den) &&
    c.limits.all (fun l => decide (measured c s l = true → load c s l * den ≤ l.cap * num)) &&
    (num == 0 || c.limits.any fun l => measured c s l && decide (0 < l.cap) &&
      load c s l * den == l.cap * num)

theorem accept_iff (c : Case) (m n d w : Nat) :
    accept c m n d w = true ↔ ∃ s, finish c = some s ∧ Fits c s ∧ Score c s m n d w := by
  unfold accept
  cases finish c <;> simp [Fits, Score, and_assoc, List.all_eq_true, List.any_eq_true]
  rename_i s
  intros
  constructor
  · intro f l hl ht
    exact (f l hl).resolve_left (by simp [ht])
  · intro f l hl
    cases e : measured c s l with
    | false => exact Or.inl rfl
    | true => exact Or.inr (f l hl e)

theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (h : α → Nat) :
    ((xs.filter p).map h).sum = (xs.map fun x => if p x then h x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases e : p x <;> simp [e, ih]

/-! `accept` rescans every VM for every limit. `quick` adds up each host's VMs
once, then reads all of that host's limits. It proves the same statement. -/

def plus : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys

def total (rows : List (List Nat)) : List Nat := rows.foldr plus []

theorem plus_get (xs ys : List Nat) (d : Nat) :
    (plus xs ys)[d]?.getD 0 = xs[d]?.getD 0 + ys[d]?.getD 0 := by
  induction xs generalizing ys d with
  | nil => simp [plus]
  | cons x xs ih => cases ys <;> cases d <;> simp [plus, ih]

theorem total_get (rows : List (List Nat)) (d : Nat) :
    (total rows)[d]?.getD 0 = (rows.map fun r => r[d]?.getD 0).sum := by
  induction rows with
  | nil => rfl
  | cons r rows ih => rw [total, List.foldr_cons, plus_get, ← total, ih]; rfl

def residents (c : Case) (h : Nat) : List Nat :=
  total ((c.jobs.filter fun x => x.src == h).map VM.before)
def guests (c : Case) (s : State) (h : Nat) : List Nat :=
  total (((c.jobs.zip s.loc).filter fun p => p.2 == h).map fun p => p.1.quantities)

def rowLoad (c : Case) (s : State) (l : Limit) (here : List Nat) : Nat :=
  if l.sticky then load c s l else here[l.dim]?.getD 0

def rowOK (c : Case) (s : State) (num den : Nat) (l : Limit) (was : List Nat) (here : List Nat) : Bool :=
  (if c.noWorse && decide (l.cap < was[l.dim]?.getD 0) then decide (Within c s l)
    else decide (rowLoad c s l here ≤ l.cap)) &&
  (decide (rowLoad c s l here * den ≤ l.cap * num) || !measured c s l)

def rowTight (c : Case) (s : State) (num den : Nat) (l : Limit) (here : List Nat) : Bool :=
  decide (0 < l.cap) && rowLoad c s l here * den == l.cap * num && measured c s l

def scan (c : Case) (s : State) (num den : Nat) : List Limit → Nat → List Nat → List Nat → Bool → Bool
  | [], _, _, _, found => found
  | l::ls, h, was, here, found =>
    if l.host == h then
      rowOK c s num den l was here && scan c s num den ls h was here (found || rowTight c s num den l here)
    else
      rowOK c s num den l (residents c l.host) (guests c s l.host) &&
        scan c s num den ls l.host (residents c l.host) (guests c s l.host)
          (found || rowTight c s num den l (guests c s l.host))

def quick (c : Case) (moves num den cost : Nat) : Bool :=
  (finish c).any fun s =>
    decide c.retired.Nodup && c.retired.length == c.remove &&
    c.retired.all (fun h => c.online.contains h) &&
    c.jobs.all (validJob c) && c.pools.all (poolOK c) && c.apart.all (separated c) &&
    c.maxMoves.toList.all (fun k => decide ((moved c).length ≤ k ∧ s.moves ≤ k)) &&
    c.forbidden.all (fun row => row.any fun p => c.jobs[p.1]?.map VM.dst != some p.2) &&
    moves == (moved c).length && cost == ((moved c).map VM.cost).sum &&
    decide (0 < den) && scan c s num den c.limits 0 (residents c 0) (guests c s 0) (num == 0)

theorem rowLoad_eq (c : Case) (s : State) (l : Limit) : rowLoad c s l (guests c s l.host) = load c s l := by
  unfold rowLoad load guests
  split
  · rfl
  · rw [total_get, List.map_map, sum_filter]
    rfl

theorem residents_eq (c : Case) (l : Limit) :
    (residents c l.host)[l.dim]?.getD 0 = start c l := by
  unfold residents start
  rw [total_get, List.map_map, sum_filter]
  simp [initial]

theorem rowOK_sound {c : Case} {s : State} {num den : Nat} {l : Limit}
    (h : rowOK c s num den l (residents c l.host) (guests c s l.host) = true) :
    Within c s l ∧ (measured c s l = true → load c s l * den ≤ l.cap * num) := by
  unfold rowOK at h
  rw [rowLoad_eq, residents_eq, Bool.and_eq_true] at h
  refine ⟨?_, fun m => by simpa [m] using h.2⟩
  have h := h.1
  split at h
  · simpa using h
  · rename_i o
    unfold Within over
    simp only [o, Bool.false_and, Bool.false_eq_true, ite_false]
    simpa using h

theorem scan_sound {c : Case} {s : State} {num den : Nat} {ls : List Limit} {h : Nat} {found : Bool}
    (e : scan c s num den ls h (residents c h) (guests c s h) found = true) :
    (∀ l ∈ ls, Within c s l ∧ (measured c s l = true → load c s l * den ≤ l.cap * num)) ∧
    (found = true ∨ ∃ l ∈ ls, measured c s l = true ∧ 0 < l.cap ∧ load c s l * den = l.cap * num) := by
  induction ls generalizing h found with
  | nil => exact ⟨by simp, Or.inl e⟩
  | cons l ls ih =>
    have e : rowOK c s num den l (residents c l.host) (guests c s l.host) = true ∧
        scan c s num den ls l.host (residents c l.host) (guests c s l.host)
          (found || rowTight c s num den l (guests c s l.host)) = true := by
      rw [scan] at e
      split at e
      · rename_i k
        have k : l.host = h := by simpa using k
        subst k
        exact Bool.and_eq_true_iff.mp e
      · exact Bool.and_eq_true_iff.mp e
    obtain ⟨all, w⟩ := ih e.2
    refine ⟨List.forall_mem_cons.mpr ⟨rowOK_sound e.1, all⟩, ?_⟩
    rcases w with w | ⟨r, m, w⟩
    · rcases Bool.or_eq_true_iff.mp w with w | w
      · exact Or.inl w
      · unfold rowTight at w
        rw [rowLoad_eq] at w
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at w
        exact Or.inr ⟨l, by simp, w.2, w.1.1, w.1.2⟩
    · exact Or.inr ⟨r, by simp [m], w⟩

theorem quick_sound {c : Case} {m n d w : Nat} (h : quick c m n d w = true) :
    ∃ s, finish c = some s ∧ Fits c s ∧ Score c s m n d w := by
  unfold quick at h
  cases e : finish c with
  | none => simp [e] at h
  | some s =>
    rw [e, Option.any_some, Bool.and_eq_true] at h
    obtain ⟨h, k⟩ := h
    obtain ⟨all, tight⟩ := scan_sound k
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.any_eq_true,
      List.contains_iff_mem, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c'⟩, d'⟩, e'⟩, f⟩, g⟩, i⟩, j⟩, q⟩, r⟩ := h
    exact ⟨s, rfl, ⟨a, b, c', d', e', f, fun l hl => (all l hl).1, g, i⟩,
      j, q, r, fun l hl => (all l hl).2, by simpa using tight⟩

-- Every proposed distribution of a forced total over a vector of upper
-- bounds must respect the sum of those bounds.
inductive Bounded : List Nat → List Nat → Prop where
  | nil : Bounded [] []
  | cons {x y xs ys} : x ≤ y → Bounded xs ys → Bounded (x::xs) (y::ys)

theorem shortage (need : Nat) (caps : List Nat) (h : caps.sum < need) :
    ¬ ∃ loads : List Nat, Bounded loads caps ∧ loads.sum = need := by
  rintro ⟨loads, ok, rfl⟩
  suffices loads.sum ≤ caps.sum by omega
  clear h
  induction ok with
  | nil => simp
  | cons h _ ih => simp only [List.sum_cons]; omega

theorem lex (scale a b x y : Nat) (hx : x ≤ scale) (hy : y ≤ scale) :
    a * (scale+1) + x < b * (scale+1) + y ↔ a < b ∨ (a = b ∧ x < y) := by
  rcases Nat.lt_trichotomy a b with h|h|h
  · have := Nat.mul_le_mul_right (scale+1) (show a+1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · subst b; omega
  · have := Nat.mul_le_mul_right (scale+1) (show b+1 ≤ a by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

#print axioms accept_iff
#print axioms quick_sound
#print axioms shortage
#print axioms lex

/-- Among existing VMs only migrations are charged. Set free to true for
stays and pool removals. A unit cost gives the analogous migration count. -/
theorem cost_complement {α : Type} (xs : List α) (free : α → Bool) (cost : α → Nat) :
    ((xs.filter fun x => !(free x)).map cost).sum + ((xs.filter free).map cost).sum =
      (xs.map cost).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : free x <;> simp [h] <;> omega

/-- Utilization in ticks for one host and resource, rounded up per VM. -/
def ticks (xs : List Nat) (s c : Nat) :=
  (xs.map fun x => (x*s + (c-1)) / c).sum

theorem ticks_exact (xs : List Nat) (s c : Nat) (hc : 0 < c)
    (h : ∀ x ∈ xs, c ∣ x*s) : ticks xs s c * c = xs.sum*s := by
  induction xs with
  | nil => simp [ticks]
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [ticks, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
    rw [ih, hk, Nat.mul_add_div hc, Nat.div_eq_of_lt (show c-1 < c by omega),
        Nat.add_zero, Nat.mul_comm k]

theorem ticks_bounds (xs : List Nat) (s c : Nat) (hc : 0 < c) :
    xs.sum*s ≤ ticks xs s c * c ∧
      ticks xs s c * c ≤ xs.sum*s + xs.length*(c-1) := by
  induction xs with
  | nil => simp [ticks]
  | cons x xs ih =>
    have q := Nat.div_add_mod (x*s + (c-1)) c
    rw [Nat.mul_comm c] at q
    have := Nat.mod_lt (x*s + (c-1)) hc
    simp only [ticks, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

/-- Compare any row of a rounded optimum with a row attaining the maximum
rounded score of a competitor at the same primary objectives. For positive
scale s, the chosen utilization is at most the competitor's true peak plus n/s.
Here n bounds the number of VMs on the competitor's row. -/
theorem peak_error (xs ys : List Nat) (s c d n : Nat) (hc : 0 < c) (hd : 0 < d)
    (hn : ys.length ≤ n) (h : ticks xs s c ≤ ticks ys s d) :
    xs.sum*s*d ≤ ys.sum*s*c + n*c*d := by
  have lo := (ticks_bounds xs s c hc).1
  have hi := Nat.le_trans (ticks_bounds ys s d hd).2
    (Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.sub_le d 1)) _)
  calc
    xs.sum*s*d ≤ ticks ys s d * c * d :=
      Nat.mul_le_mul_right d (Nat.le_trans lo (Nat.mul_le_mul_right c h))
    _ = ticks ys s d * d * c := Nat.mul_right_comm _ _ _
    _ ≤ (ys.sum*s + n*d)*c := Nat.mul_le_mul_right c hi
    _ = ys.sum*s*c + n*c*d := by rw [Nat.add_mul, Nat.mul_right_comm n]

#print axioms cost_complement
#print axioms ticks_exact
#print axioms ticks_bounds
#print axioms peak_error
end Placement
