
namespace EulerProof
open PastaLean.User.Root
def inputs (n : Nat) := (List.range n).map fun i => (1:Int) + i
def run (l : List Int) : Int × Int := Id.run do
  let mut s : Int := 0
  let mut t : Int := 0
  for i in l do
    s := s + i^2
    t := t + i
  return (s,t)

theorem step (l : List Int) (i : Int) :
    run (l ++ [i]) = ((run l).1+i^2, (run l).2+i) := by
  simp [run, List.foldl_append]

theorem moments (n : Nat) :
    2 * (run (inputs n)).2 = (n:Int)*(n+1) ∧
    6 * (run (inputs n)).1 = (n:Int)*(n+1)*(2*n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs : inputs (n+1) = inputs n ++ [1 + (n:Int)] := by
      simp [inputs, List.range_succ]
    rw [hs, step]
    push_cast
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

theorem model (n : Int) :
    loop n = (run (inputs n.toNat)).2^2 - (run (inputs n.toNat)).1 := by
  have h : PastaLean.pyRange (n+1) 1 = inputs n.toNat := by
    simp [PastaLean.pyRange, inputs, List.range_eq_range']
  unfold loop
  change _ = _
  have e : PastaLean.pyRange (n +ₚ (1:Int)) 1 = inputs n.toNat := h
  rw [e]
  rfl

theorem formula_ok (n : Int) (h : 0 ≤ n) : formula n = loop n := by
  obtain ⟨ht,hs⟩ := moments n.toNat
  rw [Int.toNat_of_nonneg h] at ht hs
  rw [model]
  change (Int.fdiv (n*(n+1)) 2)^2 - Int.fdiv (n*(n+1)*(2*n+1)) 6 = _
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide), Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  congr 1
  · congr 1
    omega
  · omega

theorem all_ok (n : Int) : repaired n = loop n := by
  unfold repaired
  split
  · rw [model, Int.toNat_eq_zero.mpr (by omega)]
    rfl
  · exact formula_ok n (by omega)
example : formula (-2) ≠ loop (-2) := by decide
end EulerProof
#print axioms EulerProof.all_ok
