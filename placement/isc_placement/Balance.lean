/-! How evenly a plan leaves the load over the hosts, as exact fractions. -/
namespace Placement

def Amount.rat (a : Amount) : Rat := mkRat a.num a.den

/-- One resource to even out. The highest of `dims` counts, such as one per time step. -/
structure Aim where
  weight : Amount
  target : Option Amount
  dims : List Nat

def highest (xs : List Rat) : Rat := xs.foldl max 0

/-- The highest share of each online host for this aim, where f gives the load of a limit. A share of no capacity is 0. -/
def Aim.shares (c : Case) (f : Limit → Nat) (a : Aim) : List Rat :=
  c.online.map fun h => highest <| (c.limits.filter fun l => l.host == h && l.physical && !l.last && a.dims.contains l.dim).map
    fun l => mkRat (f l) l.cap

/-- The weight times the share of the fullest host, plus how far all hosts together are above the target. -/
def Aim.score (a : Aim) (xs : List Rat) : Rat :=
  a.weight.rat * (highest xs + match a.target with
    | none => 0
    | some t => (xs.map fun x => max 0 (x - t.rat)).sum)

def score (aims : List Aim) (table : List (List Rat)) : Rat := ((aims.zip table).map fun p => p.1.score p.2).sum

/-- The plan passes every rule, and these are the shares of the hosts before it and after it. -/
def Snapshot.Balances (s : Snapshot) (aims : List Aim) (dst ret : List Nat) (trace : Option Trace) (first last : List (List Rat)) : Prop :=
  ∃ c, s.Reads .equal c ∧ ∃ e, finish (c.follow dst ret trace) = some e ∧ Fits (c.follow dst ret trace) e ∧
    aims.map (Aim.shares c (start c)) = first ∧
    aims.map (Aim.shares (c.follow dst ret trace) (load (c.follow dst ret trace) e)) = last

/-- `shares` with each host's VMs added up once. g reads the load of a limit from the sums of its host. -/
def quickShares (c : Case) (row : Nat → List Nat) (g : Limit → List Nat → Nat) (a : Aim) : List Rat :=
  c.online.map fun h => (fun here => highest <|
    (c.limits.filter fun l => l.host == h && l.physical && !l.last && a.dims.contains l.dim).map fun l => mkRat (g l here) l.cap) (row h)

theorem quickShares_eq {c : Case} {row : Nat → List Nat} {g : Limit → List Nat → Nat} {f : Limit → Nat}
    (h : ∀ l, g l (row l.host) = f l) : Aim.shares c f = quickShares c row g := by
  funext a
  unfold Aim.shares quickShares
  refine List.map_congr_left fun k _ => congrArg highest (List.map_congr_left fun l hl => ?_)
  have e : l.host = k := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1
  rw [← h l, e]

def balanced (aims : List Aim) (c d : Case) (first last : List (List Rat)) : Bool :=
  (finish d).any fun e => aims.map (quickShares c (residents c) fun l was => was[l.dim]?.getD 0 * (l.stay + l.free)) == first &&
    aims.map (quickShares d (guests d e) (rowLoad d e)) == last

/-- `idle` and `sample` are the case without and with the plan written out, which the kernel reads faster. -/
theorem Snapshot.balances {s : Snapshot} {aims : List Aim} {dst ret : List Nat} {trace : Option Trace} {first last : List (List Rat)}
    {m n d k : Nat} (u : Units) (idle sample : Case) (whole : s.whole u [] = true) (same0 : idle = s.case u .equal [])
    (same : sample = (s.case u .equal []).follow dst ret trace) (ok : quick sample m n d k = true)
    (h : balanced aims idle sample first last = true) : s.Balances aims dst ret trace first last := by
  subst same0 same
  obtain ⟨e, he, fits, _⟩ := quick_sound ok
  refine ⟨_, ⟨u, [], whole, rfl⟩, e, he, fits, ?_⟩
  unfold balanced at h
  rw [he, Option.any_some, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← quickShares_eq (residents_eq _),
    ← quickShares_eq (rowLoad_eq _ e)] at h
  exact h

/-- No share in xs is above the one in ys. -/
def below (xs ys : List (List Rat)) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun p => p.1.length == p.2.length && (p.1.zip p.2).all fun q => decide (q.1 ≤ q.2)

#print axioms Snapshot.balances
end Placement
