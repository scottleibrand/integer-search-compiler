import Std

namespace Grid

/- Mixed radix in least significant coordinate first order. -/
def digits : List Nat → Nat → List Nat
  | [],_ => []
  | n :: ns,r => r % n :: digits ns (r/n)

def rank : List Nat → List Nat → Nat
  | n :: ns,d :: ds => d + n * rank ns ds
  | _,_ => 0

def valid : List Nat → List Nat → Prop
  | [],[] => True
  | n :: ns,d :: ds => d < n ∧ valid ns ds
  | _,_ => False

theorem decode (ns : List Nat) (r : Nat) (h : r < ns.prod) :
    valid ns (digits ns r) ∧ rank ns (digits ns r) = r := by
  induction ns generalizing r with
  | nil => simp at h; simp [digits,valid,rank]; omega
  | cons n ns ih =>
    rw [List.prod_cons] at h
    have pos : 0 < n := by cases n <;> simp_all
    have small : r/n < ns.prod := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact h)
    have recu := ih _ small
    simp only [digits,valid,rank,recu.2]
    exact ⟨⟨Nat.mod_lt _ pos,recu.1⟩,Nat.mod_add_div ..⟩

theorem encode (ns ds : List Nat) (h : valid ns ds) :
    rank ns ds < ns.prod ∧ digits ns (rank ns ds) = ds := by
  induction ns generalizing ds with
  | nil => cases ds <;> simp_all [valid,rank,digits]
  | cons n ns ih =>
    cases ds with
    | nil => contradiction
    | cons d ds =>
      change d < n ∧ valid ns ds at h
      have recu := ih ds h.2
      have pos : 0 < n := by omega
      simp only [rank, digits, List.prod_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.1,
        Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt h.1, Nat.zero_add, recu.2, and_true]
      have bound := Nat.mul_le_mul_left n recu.1
      rw [Nat.mul_succ] at bound
      omega

theorem split (ns ms : List Nat) (r : Nat) :
    digits (ns ++ ms) r = digits ns r ++ digits ms (r/ns.prod) := by
  induction ns generalizing r with
  | nil => simp [digits]
  | cons n ns ih =>
    simp [digits,ih,Nat.div_div_eq_div_mul]

theorem worker (n w j : Nat) (h : j < w) :
    j*n/w ≤ (j+1)*n/w ∧ (j+1)*n/w ≤ n := by
  have pos : 0 < w := by omega
  constructor
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))
  · exact Nat.le_trans (Nat.div_le_div_right (c:=w) (Nat.mul_le_mul_right n h))
      (by rw [Nat.mul_div_cancel_left _ pos]; exact Nat.le_refl _)

def accepts (sizes : List Nat) (cut bits : Nat) :=
  sizes.all (fun n => decide (0 < n)) &&
    decide (cut ≤ sizes.length ∧ sizes.prod < 2^bits)

theorem certified (sizes : List Nat) (cut bits : Nat) (h : accepts sizes cut bits = true)
    (ds : List Nat) (hd : valid sizes ds) :
    rank sizes ds < 2^bits ∧ digits sizes (rank sizes ds) = ds ∧
    digits sizes (rank sizes ds) =
      digits (sizes.take cut) (rank sizes ds) ++
      digits (sizes.drop cut) (rank sizes ds / (sizes.take cut).prod) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  have hx := encode sizes ds hd
  exact ⟨Nat.lt_trans hx.1 h.2.2,hx.2,by
    simpa only [List.take_append_drop] using split (sizes.take cut) (sizes.drop cut) (rank sizes ds)⟩

#print axioms decode
#print axioms certified
#print axioms worker
end Grid
