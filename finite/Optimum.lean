import finite.Batch

namespace Optimum
open Batch

abbrev Point := Int × Nat

def answer (xs : List Point) : Result → Prop
  | none => xs = []
  | some (v,n,r) =>
    (v,r) ∈ xs ∧
    (∀ p ∈ xs, v ≤ p.1) ∧
    (∀ s, (v,s) ∈ xs → r ≤ s) ∧
    n = (xs.filter (fun p => p.1 == v)).length

def single (p : Point) : Result := some (p.1,1,p.2)

theorem insert (p : Point) (xs : List Point) (res : Result) (h : answer xs res) :
    answer (p :: xs) (best (single p) res) := by
  obtain ⟨v,r⟩ := p
  match res with
  | none =>
    change xs = [] at h
    simp [h,best,single,answer]
  | some (w,n,s) =>
    obtain ⟨mem,least,first,count⟩ := h
    simp only [single,best]
    split
    · next less =>
      have absent : (xs.filter (fun p => p.1 == v)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        obtain ⟨ma,eq⟩ := List.mem_filter.mp ha
        have := least a ma
        simp at eq
        omega
      simp only [answer,List.mem_cons,List.filter_cons,beq_self_eq_true,ite_true,absent]
      refine ⟨Or.inl trivial,?_,?_,rfl⟩
      · rintro a (rfl|ha)
        · exact Int.le_refl _
        · exact Int.le_trans (Int.le_of_lt less) (least a ha)
      · rintro k (eq|hk)
        · cases eq; exact Nat.le_refl _
        · have h' : w ≤ v := least (v,k) hk; omega
    · next ge =>
      split
      · next lt =>
        have ne : v ≠ w := by omega
        simp only [answer,List.mem_cons,List.filter_cons,beq_iff_eq,ite_eq_right ne]
        refine ⟨Or.inr mem,?_,?_,count⟩
        · rintro a (rfl|ha)
          · exact Int.le_of_lt lt
          · exact least a ha
        · rintro k (eq|hk)
          · cases eq; contradiction
          · exact first k hk
      · next le =>
        have eq : v = w := by omega
        subst w
        simp only [answer,List.mem_cons,List.filter_cons,beq_self_eq_true,ite_true,List.length_cons]
        refine ⟨?_,?_,?_,by omega⟩
        · by_cases h : r ≤ s
          · exact Or.inl (by rw [Nat.min_eq_left h])
          · exact Or.inr (by rw [Nat.min_eq_right (by omega)]; exact mem)
        · rintro a (rfl|ha)
          · exact Int.le_refl _
          · exact least a ha
        · rintro k (eq|hk)
          · cases eq; exact Nat.min_le_left _ _
          · exact Nat.le_trans (Nat.min_le_right _ _) (first k hk)

theorem exact {X : Type} (xs : List X) (f : X → Option Point) :
    answer (xs.filterMap f) (reduce xs (fun x => (f x).bind single)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reduce,List.foldr_cons,List.filterMap_cons] at *
    cases f x with
    | none => exact ih
    | some p => exact insert p _ _ ih

#print axioms exact
end Optimum
