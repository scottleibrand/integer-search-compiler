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
