import Std

/- Scheduling, grouping and measurement are untrusted. Admissible candidates
   agree on accepted inputs and a decline executes the reference. -/
namespace RuntimePlan
variable {α β : Type} {ref : α → β}

structure Backend (ref : α → β) where
  run : α → Option β
  sound : ∀ x y, run x = some y → y = ref x

def execute (b : Backend ref) (x : α) := (b.run x).getD (ref x)

theorem execute_eq (b : Backend ref) (x : α) : execute b x = ref x := by
  unfold execute
  cases h : b.run x with
  | none => rfl
  | some y => exact b.sound x y h

-- Choices can vary across sites and with the whole trace, even adversarially.
theorem schedule (pick : α → Backend ref) (calls : List α) :
    calls.map (fun x => execute (pick x) x) = calls.map ref := by
  simp [execute_eq]

-- A cache indexed by a projection is safe only with a sufficient key.
theorem reuse {K : Type} (key : α → K) (f : K → β)
    (sufficesKey : ∀ x, f (key x) = ref x)
    (x witness : α) (eq : key witness = key x) : ref witness = ref x := by
  rw [← sufficesKey witness, eq, sufficesKey]

structure Cost where
  setup : Nat
  median : Nat

def total (n : Nat) (c : Cost) := c.setup + n*c.median

def cheapest (n : Nat) (start : Cost) (xs : List Cost) :=
  xs.foldl (fun best x => if total n x < total n best then x else best) start

theorem minimal (n : Nat) (start : Cost) (xs : List Cost) :
    ∀ c ∈ start :: xs, total n (cheapest n start xs) ≤ total n c := by
  induction xs generalizing start with
  | nil => simp [cheapest]
  | cons x xs ih =>
    intro c hc
    simp only [cheapest, List.foldl_cons]
    split
    · rename_i h
      rcases List.mem_cons.mp hc with rfl | rest
      · exact Nat.le_trans (ih x x (by simp)) (Nat.le_of_lt h)
      · exact ih x c rest
    · rename_i h
      rcases List.mem_cons.mp hc with rfl | rest
      · exact ih _ _ (by simp)
      rcases List.mem_cons.mp rest with rfl | rest
      · exact Nat.le_trans (ih _ _ (by simp)) (Nat.le_of_not_gt h)
      · exact ih _ _ (List.mem_cons_of_mem _ rest)
#print axioms minimal
#print axioms schedule
#print axioms reuse
end RuntimePlan

/- A source model for two finite loops over ordinary lists of integers.
   Only typed literals and fixed constructors enter generated certificates. -/
namespace PairSource
inductive Term where
  | x | y | k | lit (c : Int)
  | add (a b : Term) | sub (a b : Term)

def eval (x y k : Int) : Term → Int
  | .x => x
  | .y => y
  | .k => k
  | .lit c => c
  | .add a b => eval x y k a + eval x y k b
  | .sub a b => eval x y k a - eval x y k b

def test (a b : Term) (strict : Bool) (x y k : Int) : Prop :=
  if strict then eval x y k a < eval x y k b else eval x y k a ≤ eval x y k b

def indicator (a b : Term) (strict : Bool) (x y k : Int) : Nat :=
  if strict then (if eval x y k a < eval x y k b then 1 else 0)
  else (if eval x y k a ≤ eval x y k b then 1 else 0)

def source (a b : Term) (strict : Bool) (xs ys : List Int) (k : Int) : Nat :=
  (xs.map fun x => (ys.map fun y => indicator a b strict x y k).sum).sum

def below (ys : List Int) (t : Int) :=
  (ys.filter fun y => decide (y ≤ t)).length

-- The insertion index returned by a right bisection can be independently
-- checked by two neighbors on a sorted array. State the cut using take/drop.
theorem splitCount (left right : List Int) (t : Int)
    (a : ∀ y ∈ left, y ≤ t) (b : ∀ y ∈ right, t < y) :
    below (left ++ right) t = left.length := by
  have l : left.filter (fun y => decide (y ≤ t)) = left :=
    List.filter_eq_self.mpr fun y hy => by simp [a y hy]
  have r : right.filter (fun y => decide (y ≤ t)) = [] :=
    List.filter_eq_nil_iff.mpr fun y hy => by simp [b y hy]
  simp [below, List.filter_append, l, r]

theorem row (a b : Term) (strict : Bool) (x k : Int) (ys : List Int)
    (t : Int) (ok : ∀ y, test a b strict x y k ↔ y ≤ t) :
    (ys.map fun y => indicator a b strict x y k).sum = below ys t := by
  induction ys with
  | nil => simp [below]
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have h := ok y
    cases strict <;> simp [test, below, List.filter_cons, indicator] at h ⊢ <;>
      split <;> split <;> simp_all <;> omega

theorem ordered (ys zs : List Int) (t : Int) (perm : ys.Perm zs) :
    below ys t = below zs t :=
  (perm.filter (fun y => decide (y ≤ t))).length_eq

-- Flattening pair sums then reading a prefix is another implementation.
theorem histogram (xs ys : List Int) (t : Int) :
    below (xs.flatMap fun x => ys.map (x + ·)) t =
    (xs.map fun x => below ys (t-x)).sum := by
  induction xs with
  | nil => simp [below]
  | cons x xs ih =>
    have shift : below (ys.map (x + ·)) t = below ys (t-x) := by
      clear ih
      induction ys with
      | nil => simp [below]
      | cons y ys h =>
        simp only [below, List.map_cons, List.filter_cons] at h ⊢
        by_cases hy : y ≤ t-x
        · simp [hy, show x+y ≤ t by omega, h]
        · simp [hy, show ¬ x+y ≤ t by omega, h]
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, ← shift, ← ih]
    simp [below, List.filter_append]
#print axioms row
#print axioms ordered
#print axioms histogram
#print axioms splitCount
end PairSource

namespace PairSource
abbrev Bins := List (Int × Nat)

def weighted (bins : Bins) (f : Int → Nat) :=
  (bins.map fun b => b.2 * f b.1).sum

def represents (bins : Bins) (xs : List Int) : Prop :=
  ∀ f, weighted bins f = (xs.map f).sum

theorem combine (x : Int) (a b : Nat) (xs : Bins) (f : Int → Nat) :
    weighted ((x,a)::(x,b)::xs) f = weighted ((x,a+b)::xs) f := by
  simp [weighted, Nat.add_mul, Nat.add_assoc]

theorem reorder {a b : Bins} (p : a.Perm b) (f : Int → Nat) :
    weighted a f = weighted b f :=
  (p.map (fun v : Int × Nat => v.2*f v.1)).sum_nat

def price (t y : Int) : Nat := if y ≤ t then 1 else 0

theorem price_eq (t : Int) (ys : List Int) :
    (ys.map (price t)).sum = below ys t := by
  induction ys with
  | nil => simp [below]
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : y ≤ t <;> simp [below, price, h, Nat.add_comm]

-- A sum-histogram has weights cx*cy. Combining equal keys and permuting
-- entries leaves every weighted sum invariant by combine and reorder.
theorem compressed (xs ys : List Int) (a b : Bins)
    (ha : represents a xs) (hb : represents b ys) (t : Int) :
    weighted a (fun x => weighted b (fun y => price t (x+y))) =
    (xs.map fun x => below ys (t-x)).sum := by
  rw [ha]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [hb, ← price_eq]
  congr 1
  apply List.map_congr_left
  intro y _
  simp only [price]
  split <;> split <;> omega

-- A right insertion position splits a sorted table after keys ≤ t.
theorem prefixRead (l r : Bins) (t : Int)
    (left : ∀ v ∈ l, v.1 ≤ t) (right : ∀ v ∈ r, t < v.1) :
    weighted (l ++ r) (price t) = (l.map Prod.snd).sum := by
  have h : weighted r (price t) = 0 := by
    unfold weighted
    induction r with
    | nil => simp
    | cons v r ih =>
      simp only [List.map_cons, List.sum_cons, ih (fun x hx => right x (by simp [hx]))]
      simp [price, show ¬ v.1 ≤ t by have := right v (by simp); omega]
  rw [show weighted (l ++ r) (price t) =
      weighted l (price t) + weighted r (price t) by simp [weighted], h, Nat.add_zero]
  apply congrArg List.sum
  exact List.map_congr_left fun v hv => by simp [price, left v hv]
#print axioms compressed
#print axioms prefixRead
#print axioms combine
#print axioms reorder
end PairSource
