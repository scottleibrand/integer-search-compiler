import Mathlib.Data.Nat.ChineseRemainder

namespace Period

def independent : List ℕ → Bool
  | [] => true
  | q :: qs => decide (0 < q ∧ Nat.Coprime q qs.prod) && independent qs

theorem pairwise (qs : List ℕ) (h : independent qs = true) :
    qs.Pairwise Nat.Coprime ∧ ∀ q ∈ qs, q ≠ 0 := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [independent,Bool.and_eq_true,decide_eq_true_eq] at h
    have rest := ih h.2
    exact ⟨List.pairwise_cons.mpr ⟨Nat.coprime_list_prod_right_iff.mp h.1.2,rest.1⟩,
      fun r hr => by
        rcases List.mem_cons.mp hr with eq|later
        · exact eq ▸ h.1.1.ne'
        · exact rest.2 r later⟩

/-- One point of the full period for every tuple of residue choices. -/
theorem unique (qs : List ℕ) (h : independent qs = true) (a : ℕ → ℕ) :
    ∃! x : ℕ, x < qs.prod ∧ ∀ q ∈ qs, x ≡ a q [MOD q] := by
  obtain ⟨co,pos⟩ := pairwise qs h
  let w := Nat.chineseRemainderOfList a id qs co
  have lt : w.val < qs.prod := by
    simpa only [List.map_id] using Nat.chineseRemainderOfList_lt_prod a id qs co pos
  refine ⟨w.val, ⟨lt,w.property⟩, ?_⟩
  intro y hy
  have agree : y % qs.prod = w.val % qs.prod := by
    have he := Nat.chineseRemainderOfList_modEq_unique a id qs co hy.2
    rw [List.map_id] at he
    exact he
  rwa [Nat.mod_eq_of_lt hy.1,Nat.mod_eq_of_lt lt] at agree

/-- Reordering weighted union rows preserves any payoff on the final mask. -/
abbrev Row := List (ℕ × ℕ)
def applyRow (r : Row) (f : ℕ → ℕ) (u : ℕ) :=
  (r.map (fun a => a.2 * f (u ||| a.1))).sum

theorem addRow (r : Row) (f g : ℕ → ℕ) (w u : ℕ) :
    applyRow r (fun j => w * f j + g j) u = w * applyRow r f u + applyRow r g u := by
  induction r with
  | nil => simp [applyRow]
  | cons a r ih =>
    simp only [applyRow,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp only [Nat.mul_add,Nat.mul_left_comm a.2 w]
    omega

theorem commute (a b : Row) (f : ℕ → ℕ) : applyRow a (applyRow b f) = applyRow b (applyRow a f) := by
  funext u
  induction a with
  | nil =>
    simp [applyRow]
  | cons x a ih =>
    have swap : applyRow b (fun j => f (j ||| x.1)) u = applyRow b f (u ||| x.1) := by
      simp [applyRow,Nat.or_assoc,Nat.or_comm _ x.1]
    change x.2 * applyRow b f (u ||| x.1) + applyRow a (applyRow b f) u =
      applyRow b (fun j => x.2 * f (j ||| x.1) + applyRow a f j) u
    rw [addRow,swap,ih]

theorem reorder {xs ys : List Row} (h : xs.Perm ys) (f : ℕ → ℕ) :
    xs.foldr applyRow f = ys.foldr applyRow f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons,ih]
  | swap => exact commute _ _ _
  | trans _ _ ih jh => exact ih.trans jh

#print axioms unique
#print axioms reorder
end Period
