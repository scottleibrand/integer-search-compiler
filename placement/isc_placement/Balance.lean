/-! How evenly a plan leaves the load over the hosts, as exact fractions. -/
namespace Placement

def Amount.rat (a : Amount) : Rat := mkRat a.num a.den

/-- One resource to even out. The highest of `dims` counts, such as one per time step. -/
structure Aim where
  weight : Amount
  target : Option Amount
  dims : List Nat
  /-- What one typical VM needs of each resource. If there is any, an aim counts the whole guests that the load
  takes the place of, on all hosts together, within the capacity and the end limits. -/
  guest : List (Nat × Amount)
  /-- How many guests should fit on all hosts together, and what each one short of that adds. -/
  keep : Nat
  keepWeight : Amount

def highest (xs : List Rat) : Rat := xs.foldl max 0

/-- How many guests fit under a limit next to this load, given the units per 1 of each resource. -/
def Aim.fitting (u : Units) (a : Aim) (l : Limit) (load : Nat) : Nat :=
  match a.guest.lookup l.dim with
  | none => 0
  | some g => (l.cap - load) * g.den / (g.num * (u.of l.dim * (l.stay + l.free)))

/-- The share of a host, given its limits with their loads: the highest load over capacity (0 without capacity),
or the guests that the tightest limit no longer has room for. -/
def Aim.share (u : Units) (a : Aim) (rows : List (Limit × Nat)) : Rat :=
  if a.guest.isEmpty then highest (rows.map fun p => mkRat p.2 p.1.cap) else
    (fun empty now => ((empty - now : Nat) : Rat)) ((rows.map fun p => a.fitting u p.1 0).min?.getD 0)
      ((rows.map fun p => a.fitting u p.1 p.2).min?.getD 0)

/-- The limits of a host that matter for an aim. -/
def Aim.limits (a : Aim) (c : Case) (h : Nat) : List Limit :=
  c.limits.filter fun l => l.host == h && l.physical && (!l.last || !a.guest.isEmpty) && a.dims.contains l.dim

/-- For an aim with a guest, how many would fit on all online hosts without any load. -/
def Aim.empty (u : Units) (c : Case) (a : Aim) : List Rat :=
  if a.guest.isEmpty then [] else
    [(((c.online.map fun h => ((a.limits c h).map fun l => a.fitting u l 0).min?.getD 0).sum : Nat) : Rat)]

/-- The share of each online host for this aim, where f gives the load of a limit. With a guest, `empty` comes last. -/
def Aim.shares (u : Units) (c : Case) (f : Limit → Nat) (a : Aim) : List Rat :=
  (c.online.map fun h => a.share u ((a.limits c h).map fun l => (l, f l))) ++ a.empty u c

/-- The weight times the share of the fullest host, plus how far all hosts together are above the target.
With a guest, the weight times the guests lost, plus `keepWeight` for each guest short of `keep`. -/
def Aim.score (a : Aim) (xs : List Rat) : Rat :=
  if a.guest.isEmpty then
    a.weight.rat * (highest xs + match a.target with
      | none => 0
      | some t => (xs.map fun x => max 0 (x - t.rat)).sum)
  else
    a.weight.rat * xs.dropLast.sum + a.keepWeight.rat * max 0 (a.keep - (xs.getLastD 0 - xs.dropLast.sum))

def score (aims : List Aim) (table : List (List Rat)) : Rat := ((aims.zip table).map fun p => p.1.score p.2).sum

/-- The plan passes every rule, and these are the shares of the hosts before it and after it. -/
def Snapshot.Balances (s : Snapshot) (aims : List Aim) (dst ret : List Nat) (trace : Option Trace) (first last : List (List Rat)) : Prop :=
  ∃ u, s.whole u [] = true ∧ ∃ c, c = s.case u .equal [] ∧ ∃ e, finish (c.follow dst ret trace) = some e ∧ Fits (c.follow dst ret trace) e ∧
    aims.map (Aim.shares u c (start c)) = first ∧
    aims.map (Aim.shares u (c.follow dst ret trace) (load (c.follow dst ret trace) e)) = last

/-- `shares` with each host's VMs added up once. g reads the load of a limit from the sums of its host. -/
def quickShares (u : Units) (c : Case) (row : Nat → List Nat) (g : Limit → List Nat → Nat) (a : Aim) : List Rat :=
  (c.online.map fun h => (fun here => a.share u ((a.limits c h).map fun l => (l, g l here))) (row h)) ++ a.empty u c

theorem quickShares_eq {u : Units} {c : Case} {row : Nat → List Nat} {g : Limit → List Nat → Nat} {f : Limit → Nat}
    (h : ∀ l, g l (row l.host) = f l) : Aim.shares u c f = quickShares u c row g := by
  funext a
  unfold Aim.shares quickShares
  refine congrArg (· ++ _) (List.map_congr_left fun k _ => congrArg (a.share u) (List.map_congr_left fun l hl => ?_))
  have e : l.host = k := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.1.1
  rw [← h l, e]

def balanced (u : Units) (aims : List Aim) (c d : Case) (first last : List (List Rat)) : Bool :=
  (finish d).any fun e => aims.map (quickShares u c (residents c) fun l was => was[l.dim]?.getD 0 * (l.stay + l.free)) == first &&
    aims.map (quickShares u d (guests d e) (rowLoad d e)) == last

/-- `idle` and `sample` are the case without and with the plan written out, which the kernel reads faster. -/
theorem Snapshot.balances {s : Snapshot} {aims : List Aim} {dst ret : List Nat} {trace : Option Trace} {first last : List (List Rat)}
    {m n d k : Nat} (u : Units) (idle sample : Case) (whole : s.whole u [] = true) (same0 : idle = s.case u .equal [])
    (same : sample = (s.case u .equal []).follow dst ret trace) (ok : quick sample m n d k = true)
    (h : balanced u aims idle sample first last = true) : s.Balances aims dst ret trace first last := by
  subst same0 same
  obtain ⟨e, he, fits, _⟩ := quick_sound ok
  refine ⟨u, whole, _, rfl, e, he, fits, ?_⟩
  unfold balanced at h
  rw [he, Option.any_some, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ← quickShares_eq (residents_eq _),
    ← quickShares_eq (rowLoad_eq _ e)] at h
  exact h

/-- No share in xs is above the one in ys. -/
def below (xs ys : List (List Rat)) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun p => p.1.length == p.2.length && (p.1.zip p.2).all fun q => decide (q.1 ≤ q.2)

#print axioms Snapshot.balances
end Placement
