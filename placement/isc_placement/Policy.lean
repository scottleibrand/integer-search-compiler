
/- Numerical replay of plans with additional operational rules.
   Each scenario changes only the quantities assigned to survivors.
   All scenarios share a single assignment, trace, service partition and limits. -/
namespace Placement.Policy

structure Band where
  host : Nat
  dim : Nat
  soft : Nat
  hard : Nat

structure Scenario where
  proportional : List Nat
  quantities : List (List Nat)

structure Rules where
  retained : List (Nat × Nat)
  bands : List Band
  moveCaps : List (List Nat × Nat)
  scenarios : List Scenario

def scenario (c : Case) (w : Scenario) : Case :=
  { c with jobs := c.jobs.zipIdx.map fun (x, i) =>
      { x with quantities := w.quantities[i]?.getD x.quantities } }

def splitOK (c : Case) (w : Scenario) (p : Pool) : Bool :=
  if !w.proportional.contains p.id then poolOK c p else
  let members := c.jobs.filter fun x => x.pool == p.id
  let left := members.filter fun x => x.dst != 0
  p.id != 0 && !left.isEmpty && left.length + p.remove == members.length &&
    c.limits.all fun l =>
      let whole := (members.map fun x => initial x l).sum
      let basis := (left.map fun x => initial x l).sum
      left.all fun x =>
        if !l.physical then qty x l == initial x l
        else if basis == 0 then whole == 0 && qty x l == 0
        else qty x l * basis == initial x l * whole

def rate (r : Rules) (l : Limit) := r.retained[l.dim]?.getD (0, 1)
def scale (r : Rules) (l : Limit) := (rate r l).2

-- Work in units of 1/den. The difference between all load ever admitted
-- and the load still here is exactly the load of all departures, including detours.
def running (c : Case) (r : Rules) (s : State) (l : Limit) : Nat :=
  let (num, den) := rate r l
  let here := load c s { l with sticky := false }
  let admitted := start c l + (s.arrivals.map fun (v,h) =>
    if h == l.host then (c.jobs[v]?.map (fun x => qty x l)).getD 0 else 0).sum
  here * den + (admitted - here) * num

def finalLoad (c : Case) (r : Rules) (s : State) (l : Limit) : Nat :=
  if c.retired.contains l.host then 0 else running c r s l

def arrival (c : Case) (r : Rules) (s t : State) (v h : Nat) : Bool :=
  let src := s.loc[v]?.getD 0
  c.limits.all fun l =>
    let after := running c r t l
    let d := scale r l
    l.host != h || (
      ((c.jobs[v]?.map (fun x => qty x l)).getD 0 == 0 || decide (after ≤ l.cap*d)) &&
      r.bands.all fun b =>
        b.host != h || b.dim != l.dim || decide (after ≤ b.soft*d) ||
        (l.cap != 0 && decide (after < b.hard*d) &&
          c.limits.any fun home =>
            let before := running c r s home
            home.host == src && home.dim == l.dim && home.cap != 0 &&
            decide (after * home.cap < before * l.cap) &&
            decide (running c r t home < before)))

def sequenceOK (c : Case) (r : Rules) (s : State) : List Step → Bool
  | [] => true
  | op :: ops =>
    match step c s op with
    | none => false
    | some t =>
      (match op with
       | .put v h => arrival c r s t v h
       | .swap v u => arrival c r s t v (s.loc[u]?.getD 0) &&
                      arrival c r s t u (s.loc[v]?.getD 0)) &&
      sequenceOK c r t ops

-- Charge every arrival except the first placement of a VM with no source.
def charge (c : Case) (s : State) (group : List Nat) : Nat :=
  (s.arrivals.filter fun a => group.contains a.1).length -
  (c.jobs.zipIdx.filter fun (x,i) => group.contains i && x.src == 0 && x.dst != 0).length

def selected (c : Case) (r : Rules) (s : State) (l : Limit) : Bool :=
  l.selected && (!c.changedOnly ||
    c.jobs.any (fun x => (x.src == l.host || x.dst == l.host) &&
      (x.src != x.dst || x.before != x.quantities)) ||
    c.limits.any (fun z => z.host == l.host && (rate r z).1 != 0 &&
      finalLoad c r s z != start c z * scale r z))

def fits (c : Case) (r : Rules) (w : Scenario) (s : State) : Bool :=
  decide c.retired.Nodup && c.retired.length == c.remove &&
  c.retired.all (fun h => c.online.contains h) &&
  c.jobs.all (validJob c) && c.pools.all (splitOK c w) && c.apart.all (separated c) &&
  c.limits.all (fun l =>
    let cap := if over c l && (!l.physical || l.cap != 0) then start c l else l.cap
    decide (Within c s l) && decide (finalLoad c r s l ≤ cap * scale r l)) &&
  c.maxMoves.toList.all (fun k => decide ((moved c).length ≤ k ∧ s.moves ≤ k)) &&
  c.forbidden.all (fun row => row.any fun p => c.jobs[p.1]?.map VM.dst != some p.2) &&
  r.moveCaps.all (fun (group, k) => decide (charge c (direct c) group ≤ k ∧ charge c s group ≤ k)) &&
  (match c.trace with
   | none => r.bands.isEmpty
   | some tr => sequenceOK c r (startState c) tr.steps)

def valid (base : Case) (r : Rules) (w : Scenario) (num den : Nat) : Bool :=
  let c := scenario base w
  (finish c).any fun s =>
    fits c r w s && c.limits.all fun l =>
      !selected c r s l || decide (finalLoad c r s l * den ≤ l.cap * num * scale r l)

def tight (base : Case) (r : Rules) (w : Scenario) (num den : Nat) : Bool :=
  let c := scenario base w
  (finish c).any fun s =>
    c.limits.any fun l => selected c r s l && l.cap != 0 &&
      finalLoad c r s l * den == l.cap * num * scale r l

def Verified (c : Case) (r : Rules) (moves num den cost : Nat) : Prop :=
  moves = (moved c).length ∧ cost = ((moved c).map VM.cost).sum ∧
  0 < den ∧ r.scenarios ≠ [] ∧
  (∀ k ∈ r.retained, 0 < k.2 ∧ k.1 ≤ k.2) ∧
  (∀ w ∈ r.scenarios, valid c r w num den = true) ∧
  (num = 0 ∨ ∃ w ∈ r.scenarios, tight c r w num den = true)

instance (c : Case) (r : Rules) (m n d k : Nat) : Decidable (Verified c r m n d k) := by
  unfold Verified
  infer_instance

end Placement.Policy
