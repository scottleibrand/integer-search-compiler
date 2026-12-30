import Std

/-! Integer counts from partial joint observations.
A row pattern x contributes to observation s exactly when hits s x is true.
For failure sets use subset inclusion. The all-failure pattern, contributing
to every observation, is recorded separately with multiplicity q.

Adapted from squarefree-remainders/applications/reliability/Endpoint.lean. -/
namespace ISC.Joint
variable {α : Type} (hits : α → α → Bool) (c : α → Int)

abbrev Table (α : Type) := List (α × Int × Int)

def weight (p : Int × Int) (q : Int) := p.1 + p.2 * q

def total (s : α) : Table α → Int × Int
  | [] => (0,0)
  | (x,p)::xs =>
    -- A Boolean branch keeps kernel replay small.
    bif hits s x then (p.1 + (total s xs).1,p.2 + (total s xs).2) else total s xs

-- The list runs from smaller to larger patterns. Evaluate the tail first.
def build : List α → Table α
  | [] => []
  | s::ss =>
    let t := build ss
    let r := total hits s t
    (s, c s - r.1, -1 - r.2)::t

def count (s : α) (q : Int) : Table α → Int
  | [] => 0
  | (x,p)::xs =>
    (if hits s x then weight p q else 0) + count s q xs

def valid (t : Table α) (q : Int) := ∀ a ∈ t, 0 ≤ weight a.2 q

theorem eval_total (s : α) (q : Int) (t : Table α) :
    count hits s q t = weight (total hits s t) q := by
  induction t with
  | nil => simp [weight, count, total]
  | cons a t ih =>
    rcases a with ⟨x,p⟩
    cases h : hits s x <;> simp [count, total, h, ih, weight, Int.add_mul] <;> omega

theorem matches_all (refl : ∀ s, hits s s = true) (ss : List α)
    (order : ss.Pairwise (fun x y => hits y x = false)) (q : Int) :
    ∀ s ∈ ss, q + count hits s q (build hits c ss) = c s := by
  induction ss with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp order
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · simp [build, count, refl]
      rw [eval_total]
      simp [weight, Int.sub_mul]
      <;> omega
    · simpa [build, count, hx s h] using ih ht s h

theorem between (p : Int × Int) (m q : Int) (lo : 0 ≤ q) (hi : q ≤ m)
    (a : 0 ≤ weight p 0) (b : 0 ≤ weight p m) : 0 ≤ weight p q := by
  simp [weight] at *
  by_cases h : 0 ≤ p.2
  · have := Int.mul_nonneg h lo
    omega
  · have := Int.mul_nonneg (show 0 ≤ -p.2 by omega) (show 0 ≤ m-q by omega)
    rw [Int.neg_mul, Int.mul_sub] at this
    omega

theorem endpoints (refl : ∀ s, hits s s = true) (ss : List α)
    (order : ss.Pairwise (fun x y => hits y x = false)) (m : Int)
    (a : valid (build hits c ss) 0) (b : valid (build hits c ss) m)
    (q : Int) (lo : 0 ≤ q) (hi : q ≤ m) :
    valid (build hits c ss) q ∧
      ∀ s ∈ ss, q + count hits s q (build hits c ss) = c s :=
  ⟨fun x hx => between x.2 m q lo hi (a x hx) (b x hx),
   matches_all hits c refl ss order q⟩

theorem count_nonneg (s : α) (q : Int) (t : Table α) (h : valid t q) :
    0 ≤ count hits s q t := by
  induction t with
  | nil => exact Int.le_refl 0
  | cons a t ih =>
    rcases a with ⟨x,p⟩
    have hp : 0 ≤ weight p q := h (x,p) (by simp)
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    cases hx : hits s x <;> simp [count, hx] <;> omega

theorem support (ss : List α) : (build hits c ss).map Prod.fst = ss := by
  induction ss with
  | nil => rfl
  | cons x xs ih => simp [build, ih]

-- A table may contain patterns outside the observations. Its nonnegative
-- integer weights are evaluated at q. Constant weights encode arbitrary data.
-- Every other pattern must satisfy ok, so q counts all the complete rows.
def feasible (ok : α → Prop) (ss : List α) (q : Int) :=
  0 ≤ q ∧ ∃ t : Table α, valid t q ∧ (∀ a ∈ t, ok a.1) ∧
    ∀ s ∈ ss, q + count hits s q t = c s

theorem exact_range (refl : ∀ s, hits s s = true) (ok : α → Prop) (ss : List α)
    (proper : ∀ s ∈ ss, ok s)
    (order : ss.Pairwise (fun x y => hits y x = false))
    (limiting : α) (mem : limiting ∈ ss)
    (a : valid (build hits c ss) 0)
    (b : valid (build hits c ss) (c limiting)) (q : Int) :
    feasible hits c ok ss q ↔ 0 ≤ q ∧ q ≤ c limiting := by
  constructor
  · rintro ⟨lo,t,hv,_,eq⟩
    have e := eq limiting mem
    have h := count_nonneg hits limiting q t hv
    exact ⟨lo, by omega⟩
  · rintro ⟨lo,hi⟩
    have h := endpoints hits c refl ss order _ a b q lo hi
    refine ⟨lo,build hits c ss,h.1,fun x hx => proper x.1 ?_,h.2⟩
    rw [← support hits c ss]
    exact List.mem_map_of_mem hx

/-! Bit masks. A row with pattern x is counted at s when x has every bit of s. -/
def contains (s x : Nat) : Bool := (x.land s).beq s

-- Entries of an archive are (exact pattern, number of rows).
def observed (s : Nat) : List (Nat × Int) → Int
  | [] => 0
  | (x,n)::xs => (if contains s x then n else 0) + observed s xs

-- q rows have every property. All other rows have a pattern below full.
def possible (full : Nat) (rows : List (Nat × Int)) (q : Int) :=
  0 ≤ q ∧ ∃ archive : List (Nat × Int), (∀ a ∈ archive, a.1 < full ∧ 0 ≤ a.2) ∧
    ∀ r ∈ rows, q + observed r.1 archive = r.2

def hit (s x : Nat × Int) : Bool := contains s.1 x.1

theorem hit_refl (s : Nat × Int) : hit s s = true := by simp [hit, contains]

theorem observed_count (s : Nat × Int) (q : Int) (t : Table (Nat × Int)) :
    observed s.1 (t.map (fun a => (a.1.1, weight a.2 q))) = count hit s q t := by
  induction t with
  | nil => rfl
  | cons a t ih => cases h : contains s.1 a.1.1 <;> simp [observed, count, hit, h, ih]

theorem count_observed (s : Nat × Int) (q : Int) (w : List (Nat × Int)) :
    count hit s q (w.map (fun a => ((a.1,0),(a.2,0)))) = observed s.1 w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [observed, count, hit, weight, ih]

-- Strictly increasing from a lower bound, in one pass.
def ascending : Nat → List (Nat × Int) → Bool
  | _, [] => true
  | k, r::rs => k.ble r.1 && ascending (r.1+1) rs

theorem ascending_ge (k : Nat) (rs : List (Nat × Int)) (h : ascending k rs = true) :
    ∀ r ∈ rs, k ≤ r.1 := by
  induction rs generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp [ascending] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · have := ih _ h.2 r hr
      omega

theorem ascending_order (k : Nat) (rs : List (Nat × Int)) (h : ascending k rs = true) :
    rs.Pairwise (fun x y => hit y x = false) := by
  induction rs generalizing k with
  | nil => exact .nil
  | cons x xs ih =>
    simp [ascending] at h
    refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih _ h.2⟩
    have lt := ascending_ge _ xs h.2 y hy
    have le : x.1.land y.1 ≤ x.1 := Nat.and_le_left
    cases e : (x.1.land y.1).beq y.1
    · exact e
    · have := Nat.eq_of_beq_eq_true e
      omega

-- Run in the kernel on concrete counts. The table is built once.
def accepts (full : Nat) (rows : List (Nat × Int)) (m : Int) : Bool :=
  ascending 0 rows && rows.all (fun r => (r.1+1).ble full) && rows.any (fun r => decide (r.2 = m)) &&
    (build hit Prod.snd rows).all (fun a => decide (0 ≤ weight a.2 0) && decide (0 ≤ weight a.2 m))

theorem accepted (full : Nat) (rows : List (Nat × Int)) (m : Int)
    (h : accepts full rows m = true) (q : Int) :
    possible full rows q ↔ 0 ≤ q ∧ q ≤ m := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨order,proper⟩,limiting,mem,rfl⟩,ends⟩ := h
  rw [← exact_range hit Prod.snd hit_refl (fun r => r.1 < full) rows proper
    (ascending_order 0 rows order) limiting mem (fun a h => (ends a h).1) (fun a h => (ends a h).2) q]
  constructor
  · rintro ⟨lo,w,hw,eq⟩
    refine ⟨lo,w.map (fun a => ((a.1,0),(a.2,0))),?_,?_,fun r hr => ?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      simpa [weight] using (hw b hb).2
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact (hw b hb).1
    · rw [count_observed]
      exact eq r hr
  · rintro ⟨lo,t,hv,hp,eq⟩
    refine ⟨lo,t.map (fun a => (a.1.1, weight a.2 q)),?_,fun r hr => ?_⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨hp b hb,hv b hb⟩
    · rw [observed_count]
      exact eq r hr

#print axioms support
#print axioms accepted
end ISC.Joint
