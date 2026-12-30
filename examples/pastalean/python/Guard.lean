
namespace PairProof

def uniform (v : Int) (xs : List Int) (b : Bool) : Bool := Id.run do
  let mut ok := b
  for x in xs do
    if x ≠ v then ok := false
  return ok

theorem uniform_ok (v : Int) (xs : List Int) (b : Bool) :
    uniform v xs b = true → ∀ x ∈ xs, x = v := by
  induction xs generalizing b with
  | nil => simp
  | cons x xs ih =>
    have aux (l : List Int) : uniform v l false = false := by
      induction l with
      | nil => rfl
      | cons z zs h =>
        unfold uniform at *
        simp only [List.forIn_cons]
        split <;> exact h
    by_cases e : x = v
    · subst x
      simp only [uniform, List.forIn_cons, ne_eq, not_true_eq_false, ↓reduceIte]
      intro h
      exact List.forall_mem_cons.mpr ⟨rfl, ih b h⟩
    · have h : uniform v (x::xs) b = false := by
        unfold uniform
        simp only [List.forIn_cons]
        rw [ite_eq_left e]
        exact aux xs
      simp [h]

theorem sameRow (xs ys : List Int) (k v : Int) (h : ∀ x ∈ xs, x = v) :
    count k xs ys = xs.length * row k ys v := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have e := ih (fun z hz => h z (by simp [hz]))
    simp only [count] at *
    simp [e, h x (by simp), Nat.succ_mul, Nat.add_comm]

theorem python_ok (xs ys : List Int) (limit : Int) :
    optimized xs ys limit = delayed xs ys limit := by
  cases xs with
  | nil => rfl
  | cons v vs =>
    change (if uniform v (v::vs) true = true then
        inner (limit-7) v ys 0 * (↑(v::vs).length : Int)
      else delayed (v::vs) ys limit) = _
    split
    · rename_i h
      change _ = outer (limit-7) (v::vs) ys 0
      rw [inner_ok, outer_ok, sameRow _ _ _ v (uniform_ok _ _ _ h)]
      simp [Int.mul_comm]
    · rfl
end PairProof
#print axioms PairProof.python_ok

namespace PairProof
theorem dispatch_ok (xs ys : List Int) (limit : Int) :
    dispatch xs ys limit = delayed xs ys limit := by
  simp only [dispatch, python_ok, dite_eq_ite, ite_self]
end PairProof
#print axioms PairProof.dispatch_ok
