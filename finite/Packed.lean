import finite.Batch

namespace Packed
open Batch

structure Split where
  terms : List Nat
  left : List Nat
  right : List Nat

def fits (l : Layout) (cut : Nat) (q : Split) : Bool :=
  q.terms.isPerm (q.left ++ q.right) &&
  q.left.all (fun i => (axesOf l i).all (fun a => a < cut)) &&
  q.right.all (fun i => (axesOf l i).all (fun a => cut ≤ a))

def splice (cut : Nat) (x y : Env) : Env := fun i => if i < cut then x i else y i

theorem subtotals (l : Layout) (cut : Nat) (q : Split) (h : fits l cut q = true)
    (t : Tables) (x y : Env) :
    total (readAt l t (splice cut x y)) q.terms =
    total (readAt l t x) q.left + total (readAt l t y) q.right := by
  simp only [fits,Bool.and_eq_true,List.isPerm_iff,List.all_eq_true,decide_eq_true_eq] at h
  rw [total_perm _ h.1.1,total_append]
  congr 1
  · apply total_congr
    intro i hi
    unfold readAt
    congr 1
    exact List.map_congr_left (fun j hj => ite_eq_left (h.1.2 i hi j hj))
  · apply total_congr
    intro i hi
    unfold readAt
    congr 1
    exact List.map_congr_left (fun j hj => ite_eq_right (Nat.not_lt.mpr (h.2 i hi j hj)))

theorem threshold (l : Layout) (cut : Nat) (q : Split) (h : fits l cut q = true)
    (t : Tables) (x y : Env) (cap : Int) :
    total (readAt l t (splice cut x y)) q.terms ≤ cap ↔
    total (readAt l t y) q.right ≤ cap - total (readAt l t x) q.left := by
  rw [subtotals l cut q h]; omega

theorem intersect (xs ys : Nat) (i : Nat) :
    (xs &&& ys).testBit i = (xs.testBit i && ys.testBit i) := Nat.testBit_and ..

/-- Each bit plane in increasing rank order keeps zeroes if any are left.
    Equal ranks keep every tied input. -/
def narrow (r : Nat → Nat) (n : Nat) (xs : List Nat) : List Nat :=
  let zeros := xs.filter (fun i => r i < n)
  if zeros.isEmpty then xs else zeros

theorem keep (r : Nat → Nat) (n : Nat) (xs : List Nat) (i : Nat)
    (hi : i ∈ xs) (optimal : ∀ j ∈ xs, r i ≤ r j) : i ∈ narrow r n xs := by
  simp only [narrow]
  split
  · exact hi
  · next h =>
    by_cases le : r i < n
    · simp [hi,le]
    · have e : xs.filter (fun j => decide (r j < n)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        obtain ⟨mem,lt⟩ := List.mem_filter.mp hj
        have := optimal j mem
        have := of_decide_eq_true lt
        omega
      simp [e] at h

#print axioms threshold
#print axioms intersect
#print axioms keep
end Packed

namespace Packed

/-- Descend the binary rank trie, retaining all winning positions. -/
def winners (r : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | n+1,lo,xs =>
    let mid := lo + 2^n
    let lower := xs.filter fun i => r i < mid
    if lower = [] then winners r n mid xs else winners r n lo lower

theorem all_ties (r : Nat → Nat) (n lo : Nat) (xs : List Nat)
    (bounds : ∀ i ∈ xs, lo ≤ r i ∧ r i < lo + 2^n) (k : Nat) :
    k ∈ winners r n lo xs ↔ k ∈ xs ∧ ∀ j ∈ xs, r k ≤ r j := by
  induction n generalizing lo xs with
  | zero =>
    simp only [winners,Nat.pow_zero] at *
    exact ⟨fun hk => ⟨hk,fun j hj => by have := bounds k hk; have := bounds j hj; omega⟩,
      fun h => h.1⟩
  | succ n ih =>
    simp only [winners]
    split
    · next empty =>
      apply ih
      intro i hi
      have b := bounds i hi
      rw [Nat.pow_succ] at b
      have missing : ¬ r i < lo + 2^n := by
        intro lt
        have impossible : i ∈ xs.filter (fun j => decide (r j < lo + 2^n)) := by simp [hi,lt]
        rw [empty] at impossible
        contradiction
      omega
    · next nonempty =>
      rw [ih lo _ (by
        intro i hi
        obtain ⟨h,t⟩ := List.mem_filter.mp hi
        exact ⟨(bounds i h).1,of_decide_eq_true t⟩)]
      simp only [List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hk,lt⟩,small⟩
        refine ⟨hk,fun j hj => ?_⟩
        by_cases h : r j < lo + 2^n
        · exact small j ⟨hj,h⟩
        · omega
      · rintro ⟨hk,small⟩
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨mem,t⟩ := List.mem_filter.mp hi
        exact ⟨⟨hk,Nat.lt_of_le_of_lt (small i mem) (of_decide_eq_true t)⟩,fun j hj => small j hj.1⟩

theorem plane (r p n : Nat) (low : p*2^(n+1) ≤ r) (high : r < (p+1)*2^(n+1)) :
    r.testBit n = false ↔ r < p*2^(n+1) + 2^n := by
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_succ] at *
  have pos := Nat.two_pow_pos n
  have a : p*2 ≤ r / 2^n := (Nat.le_div_iff_mul_le pos).mpr (by
    rw [Nat.mul_assoc,Nat.mul_comm 2]; exact low)
  have b : r / 2^n < (p+1)*2 := (Nat.div_lt_iff_lt_mul pos).mpr (by
    rw [Nat.mul_assoc,Nat.mul_comm 2]; exact high)
  have c := Nat.div_lt_iff_lt_mul (x:=r) (y:=p*2+1) pos
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm 2] at c
  simp only [decide_eq_false_iff_not]
  omega

#print axioms all_ties
#print axioms plane
end Packed

namespace Packed

/-- A threshold sweep keeps its old bits and ORs in the newly affordable
    suffixes, one at a time. No assumption about tie order is needed. -/
def mark (bits : Nat) (xs : List (Int × Nat)) :=
  xs.foldl (fun b p => b ||| (1 <<< p.2)) bits

theorem marks (bits : Nat) (xs : List (Int × Nat)) (k : Nat) :
    (mark bits xs).testBit k = true ↔
      bits.testBit k = true ∨ ∃ p ∈ xs, p.2 = k := by
  induction xs generalizing bits with
  | nil => simp [mark]
  | cons p ps ih =>
    unfold mark at *
    rw [List.foldl_cons,ih,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
    simp only [List.mem_cons, Bool.or_eq_true, decide_eq_true_eq]
    grind

def sortedCut (cap : Int) (paid todo : List (Int × Nat)) :=
  (∀ p ∈ paid, p.1 ≤ cap) ∧ (∀ p ∈ todo, cap < p.1)

theorem sweep (cap : Int) (paid new todo : List (Int × Nat))
    (hc : sortedCut cap (paid ++ new) todo) (k : Nat) :
    (mark (mark 0 paid) new).testBit k = true ↔
      ∃ p ∈ paid ++ new ++ todo, p.2 = k ∧ p.1 ≤ cap := by
  rw [show mark (mark 0 paid) new = mark 0 (paid ++ new) by simp [mark], marks]
  simp only [Nat.zero_testBit, Bool.false_eq_true,false_or]
  constructor
  · rintro ⟨p,hp,e⟩
    exact ⟨p,List.mem_append_left _ hp,e,hc.1 p hp⟩
  · rintro ⟨p,hp,e,le⟩
    rcases List.mem_append.mp hp with h | h
    · exact ⟨p,h,e⟩
    · exact False.elim ((Int.not_lt.mpr le) (hc.2 p h))

#print axioms sweep
end Packed
