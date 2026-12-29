/-! What is left of a fleet when one host fails after a plan is done. That is a
snapshot of its own, so the same rules and the same checks apply to it. -/
namespace Placement

namespace Amount
def reduced (n d : Nat) : Amount := ⟨n / n.gcd d, d / n.gcd d⟩
def add (a b : Amount) : Amount := reduced (a.num * b.den + b.num * a.den) (a.den * b.den)
def sub (a b : Amount) : Amount := reduced (a.num * b.den - b.num * a.den) (a.den * b.den)
/-- The part of a that is not in the fraction b. -/
def without (a b : Amount) : Amount := reduced (a.num * (b.den - b.num)) (a.den * b.den)
def split (a : Amount) (n : Nat) : Amount := reduced a.num (a.den * n)
def le (a b : Amount) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def total (xs : List Amount) : Amount := xs.foldl add ⟨0, 1⟩
end Amount

/-- What happens to the VMs of a failed host. If the service is in `takeover`, its other VMs
take on equal parts of the VM's use of the listed resources. If it is in `down`, the VM stays
down. Every other VM has to start on another host. `limits` has (host, dim, most) where a
host may carry something else than its capacity during a failure. -/
structure Reaction where
  takeover : List (Nat × List Nat)
  down : List Nat
  limits : List (Nat × Nat × Amount)

namespace Snapshot
variable (s : Snapshot) (r : Reaction) (final ret : List Nat) (f : Nat)

/-- The VMs of a service on the hosts that p selects. A VM without a host is on host 0. -/
def those (service : Nat) (p : Nat → Bool) : List Request :=
  (s.vms.zipIdx.filter fun x => x.1.service == service && p (final.getD x.2 0)).map (·.1)

/-- What the VMs of a service on host f used of a resource. -/
def lost (service d : Nat) : Amount := .total ((s.those final service (· == f)).map fun x => x.demand.getD d ⟨0, 1⟩)

def survivors (service : Nat) : Nat := (s.those final service fun h => h != 0 && h != f).length

/-- What VMs that left host h did not give back. -/
def residue (h d : Nat) : Amount := .total ((s.vms.zipIdx.filter fun x => x.1.src == h && final.getD x.2 0 != h).map
  fun x => (x.1.demand.getD d ⟨0, 1⟩).without (s.credit.getD d ⟨1, 1⟩))

def most (h d : Nat) (cap : Amount) : Amount :=
  ((r.limits.find? fun l => l.1 == h && l.2.1 == d).map (·.2.2)).getD cap

/-- A VM of the fleet once host f has failed. -/
def left (x : Request) (h : Nat) : Request :=
  let shared := r.takeover.lookup x.service
  if h == 0 || h == f && (shared.isSome || r.down.contains x.service) then { x with src := 0, allowed := [], optional := true }
  else if h == f then { x with src := 0, allowed := x.allowed.filter fun k => k != f && !ret.contains k, optional := false }
  else { x with
    src := h, allowed := [h], optional := false
    demand := x.demand.zipIdx.map fun a =>
      if (shared.getD []).contains a.2 then a.1.add ((s.lost final f x.service a.2).split (s.survivors final f x.service)) else a.1 }

/-- The fleet once host f has failed. Limits on moves, forbidden plans and exceptions for what was wrong before do not apply. -/
def after : Snapshot :=
  { s with
    capacity := s.capacity.zipIdx.map fun row => row.1.zipIdx.map fun c =>
      (most r (row.2+1) c.2 c.1).sub (s.residue final (row.2+1) c.2)
    offline := f :: ret ++ s.offline, retire := 0
    vms := s.vms.zipIdx.map fun x => s.left r final ret f x.1 (final.getD x.2 0)
    noWorse := false, maxMoves := none, moveCaps := [], forbidden := [], pools := [], bands := [], ends := [], arrivals := [], changedOnly := false }

/-- Some other VM can take over from each one that needs it, and no host is over a limit by what departed VMs left there. -/
def covered : Bool :=
  r.takeover.all (fun t => (s.those final t.1 (· == f)).isEmpty || s.survivors final f t.1 != 0) &&
  s.capacity.zipIdx.all fun row => f == row.2+1 || ret.contains (row.2+1) || s.offline.contains (row.2+1) ||
    row.1.zipIdx.all fun c => (s.residue final (row.2+1) c.2).le (most r (row.2+1) c.2 c.1)

/-- If host f fails, there is a place for every VM that has to start again, and every
rule and limit holds with the load that others take over. -/
def Survives : Prop :=
  s.covered r final ret f = true ∧
    ∃ home moves num den cost, (s.after r final ret f).Passes .equal home [] none moves num den cost

theorem survives {s : Snapshot} {r : Reaction} {final ret : List Nat} {f : Nat} (home : List Nat) {m n d k : Nat}
    (u : Units) (sample : Case) (covered : s.covered r final ret f = true)
    (whole : (s.after r final ret f).whole u [] = true)
    (same : sample = ((s.after r final ret f).case u .equal []).follow home [] none)
    (h : quick sample m n d k = true) : s.Survives r final ret f :=
  ⟨covered, home, m, n, d, k, Snapshot.passes u [] sample whole same h⟩

#print axioms survives
end Snapshot
end Placement
