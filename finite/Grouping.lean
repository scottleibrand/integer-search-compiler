import finite.Elimination

namespace Grouping
open Batch Elimination

/- A signature concatenates the complete incident slices of a digit in
   fixed factor order. At fixed other digits the remaining computation
   may use any function of those slices. -/
abbrev Signature := List Int
structure Group where
  rep : Nat
  copies : Nat
  others : List Nat

def members (b : Group) := b.rep :: b.others

def valid (s : List Signature) (b : Group) : Bool :=
  b.copies == (members b).length && b.others.all fun i =>
    b.rep ≤ i && s[i]? == s[b.rep]?

def accepts (s : List Signature) (gs : List Group) : Bool :=
  (gs.flatMap members).isPerm (List.range s.length) && gs.all (valid s)

def weight (p d n : Nat) : Result := some (0,n,d*p)

theorem permute {X : Type} (f : X → Result) {xs ys : List X} (h : xs.Perm ys) :
    reduce xs f = reduce ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [reduce,List.foldr_cons] at *; rw [ih]
  | swap => simp only [reduce,List.foldr_cons]; rw [← assoc,comm _ (f _),assoc]
  | trans _ _ a b => exact a.trans b

theorem copies (r p : Nat) (xs : List Nat) (least : ∀ i ∈ xs, r ≤ i) :
    reduce (r :: xs) (fun i => weight p i 1) = weight p r (xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have le := Nat.mul_le_mul_right p (least i (by simp))
    change best (weight p r 1) (best (weight p i 1) (reduce xs _)) = _
    rw [← assoc, comm (weight p r 1), assoc]
    specialize ih (fun j hj => least j (by simp [hj]))
    change best (weight p i 1) (reduce (r :: xs) (fun j => weight p j 1)) = _
    rw [ih]
    simp [weight,best,Nat.min_eq_right le,Nat.add_comm]

def digit (s : List Signature) (f : Option Signature → Result) (p d : Nat) :=
  join (weight p d 1) (f s[d]?)

theorem one (s : List Signature) (f : Option Signature → Result) (p : Nat)
    (b : Group) (h : valid s b = true) :
    reduce (members b) (digit s f p) = join (weight p b.rep b.copies) (f s[b.rep]?) := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  have aux (ds : List Nat) (same : ∀ i ∈ ds, s[i]? = s[b.rep]?) :
      reduce ds (digit s f p) = reduce ds (fun i => join (weight p i 1) (f s[b.rep]?)) := by
    induction ds with
    | nil => rfl
    | cons i ds ih =>
      specialize ih (fun j hj => same j (by simp [hj]))
      simp only [reduce,List.foldr_cons,digit] at *
      rw [same i (by simp),ih]
  rw [aux _ (by
    intro i hi
    rcases List.mem_cons.mp hi with h'|h'
    · rw [h']
    · exact (h.2 i h').2), factor_out, h.1]
  exact congrArg (fun a => join a (f s[b.rep]?)) (copies _ _ _ fun i hi => (h.2 i hi).1)

theorem certified (s : List Signature) (gs : List Group) (check : accepts s gs = true)
    (f : Option Signature → Result) (p : Nat) :
    reduce (List.range s.length) (digit s f p) =
    reduce gs (fun b => join (weight p b.rep b.copies) (f s[b.rep]?)) := by
  simp only [accepts, Bool.and_eq_true,List.isPerm_iff,List.all_eq_true] at check
  rw [← permute _ check.1]
  have h := check.2
  clear check
  induction gs with
  | nil => rfl
  | cons b gs ih =>
    rw [List.flatMap_cons, chunks, one _ _ _ _ (h b (by simp)), ih (fun i hi => h i (by simp [hi]))]
    rfl

#print axioms certified
end Grouping
