-- A plan is local to a single batch. Only a witnessed key, width and value
-- can be consumed. No correctness property of the grouping heuristic is needed.
structure Call where
  id : Nat
  args : Request
  proposal : Option Int

namespace Sharing
variable {K V : Type} [BEq K] [Hashable K]

structure Entry (build : K → Nat → V) where
  key : K
  width : Nat
  value : V
  valid : value = build key width

structure Memo (build : K → Nat → V) [BEq K] [Hashable K] where
  rows : Std.HashMap K (Entry build)
  units : Nat
  uses : Nat

def plan (build : K → Nat → V) (calls : List (Option Call))
    (demand : Call → Option (K × Nat)) : Memo build :=
  let sizes := calls.foldl (fun (seen : Std.HashMap K (Nat × Nat)) call =>
    match call.bind demand with
    | none => seen
    | some (key, width) =>
      let (prev, n) := seen.getD key (0, 0)
      seen.insert key (max prev width, n + 1)) {}
  sizes.fold (fun (m : Memo build) key size =>
    let (width, n) := size
    if n < 2 || m.units + width > 2000000 || m.rows.size ≥ 256 then m
    else
      let e : Entry build := ⟨key, width, build key width, rfl⟩
      ⟨m.rows.insert key e, m.units + width, m.uses + n⟩) ⟨{}, 0, 0⟩

variable {build : K → Nat → V} [DecidableEq K]

def read (m : Memo build) (d : K × Nat) (consume : V → Int) (miss : Unit → Int) : Int :=
  match m.rows[d.1]? with
  | none => miss ()
  | some e =>
    if e.key = d.1 ∧ d.2 ≤ e.width then consume e.value else miss ()

theorem read_eq (m : Memo build) (d : K × Nat) (consume : V → Int) (miss : Unit → Int)
    (ok : ∀ w, d.2 ≤ w → consume (build d.1 w) = miss ()) :
    read m d consume miss = miss () := by
  unfold read
  split
  · rfl
  · rename_i e _
    split
    · rename_i h
      rw [e.valid, h.1, ok _ h.2]
    · rfl
end Sharing
