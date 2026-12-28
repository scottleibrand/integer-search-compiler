import Std

namespace Placement
-- Positive host IDs. Zero in the source field means a new VM.
structure VM where
  src : Nat
  dst : Nat
  allowed : List Nat
  quantities : List Nat

structure Limit where
  host : Nat
  dim : Nat
  cap : Nat
  measured : Bool

structure Case where
  online : List Nat
  retired : List Nat
  remove : Nat
  jobs : List VM
  apart : List (Nat × Nat)
  limits : List Limit

def load (xs : List VM) (l : Limit) : Nat :=
  (xs.map fun x => if x.dst = l.host then x.quantities[l.dim]?.getD 0 else 0).sum

def Fits (c : Case) : Prop :=
  c.retired.Nodup ∧ c.retired.length = c.remove ∧
  (∀ h ∈ c.retired, h ∈ c.online) ∧
  (∀ x ∈ c.jobs, x.dst ∈ c.online ∧ x.dst ∈ x.allowed ∧ x.dst ∉ c.retired) ∧
  (∀ p ∈ c.apart, (c.jobs[p.1]?.map VM.dst) ≠ (c.jobs[p.2]?.map VM.dst)) ∧
  ∀ l ∈ c.limits, load c.jobs l ≤ l.cap

def Score (c : Case) (moves num den : Nat) : Prop :=
  moves = (c.jobs.filter fun x => x.src != 0 && x.src != x.dst).length ∧
  0 < den ∧
  (∀ l ∈ c.limits, l.measured = true → load c.jobs l * den ≤ l.cap * num) ∧
  (num = 0 ∨ ∃ l ∈ c.limits, l.measured = true ∧ 0 < l.cap ∧
    load c.jobs l * den = l.cap * num)

def accept (c : Case) (moves num den : Nat) : Bool :=
  decide c.retired.Nodup && c.retired.length == c.remove &&
  c.retired.all (fun h => c.online.contains h) &&
  c.jobs.all (fun x => c.online.contains x.dst && x.allowed.contains x.dst &&
    !c.retired.contains x.dst) &&
  c.apart.all (fun p => c.jobs[p.1]?.map VM.dst != c.jobs[p.2]?.map VM.dst) &&
  c.limits.all (fun l => decide (load c.jobs l ≤ l.cap)) &&
  moves == (c.jobs.filter fun x => x.src != 0 && x.src != x.dst).length &&
  decide (0 < den) &&
  c.limits.all (fun l => !l.measured || decide (load c.jobs l * den ≤ l.cap * num)) &&
  (num == 0 || c.limits.any fun l => l.measured && decide (0 < l.cap) &&
    load c.jobs l * den == l.cap * num)

theorem accept_iff (c : Case) (m n d : Nat) :
    accept c m n d = true ↔ Fits c ∧ Score c m n d := by
  simp [accept, Fits, Score, and_assoc, List.all_eq_true, List.any_eq_true]
  intros
  constructor
  · intro f l hl ht
    exact (f l hl).resolve_left (by simp [ht])
  · intro f l hl
    cases e : l.measured with
    | false => exact Or.inl rfl
    | true => exact Or.inr (f l hl e)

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
#print axioms shortage
#print axioms lex
end Placement
