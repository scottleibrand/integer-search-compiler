/-! The snapshot as written, with amounts as fractions, and its meaning as a
`Case` in whole units. Any unit that makes every amount whole gives the same
answers, so statements quantify over all of them (`Reads`). -/
namespace Placement

/-- The amount num/den. -/
structure Amount where
  num : Nat
  den : Nat

/-- A VM. Hosts are numbered from 1, and src is 0 for a VM without a host. -/
structure Request where
  src : Nat
  allowed : List Nat
  demand : List Amount
  service : Nat
  cost : Nat
  optional : Bool

/-- `remove` placed VMs of the service go. The rest must fit under every way of sharing. -/
structure Shrink where
  service : Nat
  remove : Nat
  ways : List Share

structure Band where
  host : Nat
  dim : Nat
  soft : Amount
  hard : Amount

/-- `ends` has (host, dim, most) for the end of the plan, and `arrivals` for a host that a VM just moved to.
`domains` has one list per kind of domain, such as racks. It holds the hosts of each domain.
An entry (kind, service, n) of `domainCaps` allows n VMs of the service in each. -/
structure Snapshot where
  capacity : List (List Amount)
  offline : List Nat
  retire : Nat
  vms : List Request
  apart : List (Nat × Nat)
  caps : List (Nat × Nat)
  noWorse : Bool
  maxMoves : Option Nat
  moveCaps : List (Nat × Nat)
  forbidden : List (List (Nat × Nat))
  domains : List (List (List Nat))
  domainCaps : List (Nat × Nat × Nat)
  pools : List Shrink
  credit : List Amount
  bands : List Band
  ends : List (Nat × Nat × Amount)
  arrivals : List (Nat × Nat × Amount)
  peak : List Nat
  changedOnly : Bool

/-- u units make up 1, and the amount is a whole number of them. -/
def Amount.whole (a : Amount) (u : Nat) : Bool := a.den != 0 && u % a.den == 0
def Amount.units (a : Amount) (u : Nat) : Nat := a.num * (u / a.den)

/-- Units per 1 of each resource. -/
abbrev Units := List Nat
def Units.of (u : Units) (d : Nat) : Nat := List.getD u d 1

def tally (u : Units) (xs : List Amount) : List Nat := xs.zipIdx.map fun p => p.1.units (u.of p.2)

/-- One limit of a host, on a resource or on the VMs of a capped service. -/
inductive Row where
  | amount (host dim : Nat) (cap : Amount)
  | count (host dim cap : Nat)
  | ending (host dim : Nat) (cap : Amount)

namespace Snapshot
variable (s : Snapshot)

def online : List Nat := ((List.range s.capacity.length).map (· + 1)).filter fun h => !s.offline.contains h

def rows : List Row := s.online.flatMap fun h =>
  ((s.capacity[h-1]?.getD []).zipIdx.map fun p => .amount h p.2 p.1) ++
  (s.caps.zipIdx.map fun p => .count h (s.credit.length + p.2) p.1.2) ++
  (s.ends.filter (·.1 == h)).map fun p => .ending h p.2.1 p.2.2

/-- A credit of n/d frees n of every d units when a VM leaves. So all of a host's
quantities count d-fold. -/
def limit (u : Units) : Row → Limit
  | .amount h d cap =>
    let back := s.credit.getD d ⟨1,1⟩
    { host := h, dim := d, cap := cap.units (u.of d) * back.den, physical := true, selected := s.peak.contains d,
      stay := back.den - back.num, free := back.num,
      soft := (s.bands.find? fun b => b.host == h && b.dim == d).map fun b =>
        (b.soft.units (u.of d) * back.den, b.hard.units (u.of d) * back.den), last := false }
  | .count h d cap => ⟨h, d, cap, false, false, 0, 1, none, false⟩
  | .ending h d cap =>
    let back := s.credit.getD d ⟨1,1⟩
    ⟨h, d, cap.units (u.of d) * back.den, true, false, back.den - back.num, back.num, none, true⟩

/-- Position in a list from 1, or 0. -/
def _root_.Placement.spot (xs : List Nat) (k : Nat) : Nat := if xs.contains k then xs.idxOf k + 1 else 0

/-- q gives the resources of a pool member once the pool has shrunk. Other VMs keep theirs. -/
def job (u : Units) (q : List (Nat × List Nat)) (x : Request) (i : Nat) : VM :=
  let own := tally u x.demand
  let service := s.caps.map fun p => if x.service == p.1 then 1 else 0
  let pool := spot (s.pools.map (·.service)) x.service
  { src := x.src, dst := 0, allowed := x.allowed, before := own ++ service,
    quantities := (if pool == 0 then own else (q.lookup i).getD own) ++ service,
    cost := x.cost, optional := x.optional, pool := pool, group := spot (s.moveCaps.map (·.1)) x.service,
    service := x.service }

/-- The snapshot's ways of sharing. A pool that lacks one uses its own. -/
def ways : List Share :=
  match [Share.equal, Share.proportional].filter fun w => s.pools.any fun p => p.ways.contains w with
  | [] => [.equal]
  | ws => ws

def _root_.Placement.Shrink.share (p : Shrink) (way : Share) : Share :=
  if p.ways.contains way then way else p.ways.headD .equal

/-- Only online hosts count toward a domain. -/
def spread (p : Nat × Nat × Nat) : Spread :=
  ⟨p.2.1, p.2.2, (s.domains.getD p.1 []).map (·.filter fun h => !s.offline.contains h)⟩

def case (u : Units) (way : Share) (q : List (Nat × List Nat)) : Case :=
  { online := s.online, retired := [], remove := s.retire,
    jobs := s.vms.zipIdx.map fun p => s.job u q p.1 p.2,
    apart := s.apart, limits := s.rows.map (s.limit u), noWorse := s.noWorse, maxMoves := s.maxMoves,
    moveCaps := s.moveCaps.zipIdx.map fun p => (p.2+1, p.1.2), forbidden := s.forbidden,
    spreads := s.domainCaps.map s.spread,
    pools := s.pools.zipIdx.map fun p => ⟨p.2+1, p.1.remove, p.1.share way⟩,
    changedOnly := s.changedOnly, moveIn := s.arrivals.map fun p => s.limit u (.ending p.1 p.2.1 p.2.2), trace := none }

/-- Every amount is a whole number of units, and the snapshot is well formed. -/
def whole (u : Units) (q : List (Nat × List Nat)) : Bool :=
  let n := s.credit.length
  let fit (xs : List Amount) := xs.length == n && xs.zipIdx.all fun p => p.1.whole (u.of p.2)
  u.length == n && u.all (0 < ·) && s.capacity.all fit && s.vms.all (fun x => fit x.demand) &&
  s.bands.all (fun b => b.soft.whole (u.of b.dim) && b.hard.whole (u.of b.dim)) &&
  s.ends.all (fun e => e.2.1 < n && e.2.2.whole (u.of e.2.1)) &&
  s.arrivals.all (fun e => e.2.1 < n && e.2.2.whole (u.of e.2.1)) &&
  s.credit.all (fun a => 0 < a.den && a.num ≤ a.den && (s.pools.isEmpty || a.num == a.den)) &&
  decide (s.pools.map (·.service)).Nodup && s.pools.all (fun p => !p.ways.isEmpty && !p.ways.contains .any) &&
  s.domainCaps.all (fun p => p.1 < s.domains.length) && s.domains.all (·.all fun hs => !hs.contains 0) &&
  q.all fun p => p.2.length == n

/-- c states the snapshot in some whole units, with some new quantities for pool members.
`poolOK` holds only if those are the shares that the way of sharing prescribes. -/
def Reads (way : Share) (c : Case) : Prop := ∃ u q, s.whole u q = true ∧ c = s.case u way q
end Snapshot

/-- Close a = b by having the kernel alone compute both sides. This is faster
than deciding the equality, and nothing here is trusted beyond the kernel. -/
elab "kernel_rfl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (t, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "expected an equation"
  g.assign (← Lean.Meta.mkAppOptM ``Eq.refl #[t, a])

/-- c with a plan filled in. -/
def Case.follow (c : Case) (dst ret : List Nat) (trace : Option Trace) : Case :=
  { c with jobs := c.jobs.zipIdx.map fun p => { p.1 with dst := dst.getD p.2 0 }, retired := ret, trace := trace }

/-- The plan passes every rule of the snapshot under one way of sharing, with this score. -/
def Snapshot.Passes (s : Snapshot) (way : Share) (dst ret : List Nat) (trace : Option Trace)
    (moves num den cost : Nat) : Prop :=
  ∃ c, s.Reads way c ∧ ∃ e, finish (c.follow dst ret trace) = some e ∧
    Fits (c.follow dst ret trace) e ∧ Score (c.follow dst ret trace) e moves num den cost

/-- `sample` is the same case written out, which the kernel reads faster. -/
theorem Snapshot.passes {s : Snapshot} {way : Share} {dst ret : List Nat} {trace : Option Trace} {m n d k : Nat}
    (u : Units) (q : List (Nat × List Nat)) (sample : Case)
    (whole : s.whole u q = true) (same : sample = (s.case u way q).follow dst ret trace)
    (h : quick sample m n d k = true) : s.Passes way dst ret trace m n d k := by
  refine ⟨_, ⟨u, q, whole, rfl⟩, ?_⟩
  rw [← same]
  exact quick_sound h

#print axioms Snapshot.passes
end Placement
