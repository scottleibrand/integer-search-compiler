open RankTail

def guard (r : Request) :=
  let m := arg r 0
  let n := arg r 1
  let stop := arg r 2
  decide (0 ≤ m ∧ 0 ≤ n ∧ 0 ≤ stop ∧ (min m n + 1)*stop ≤ 2000000)

def fast (r : Request) : Int :=
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  let data := table (min m n) (max m n) (arg r 2).toNat
  first (arg r 2) (arg r 3) fun k => data[k]?.getD 0

theorem same (xs : List Nat) (f g : Nat → Bool) (h : ∀ i ∈ xs, f i = g i) :
    xs.find? f = xs.find? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons, List.find?_cons, h x (by simp),
        ih (fun i hi => h i (by simp [hi]))]

theorem correct (r : Request) (_ : guard r = true) : fast r = reference r := by
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  have eq (i : Nat) : words (min m n) (max m n) i = words m n i := by
    by_cases h : m ≤ n
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    · rw [Nat.min_eq_right (by omega : n ≤ m), Nat.max_eq_left (by omega : n ≤ m), swap]
  unfold fast reference first
  apply congrArg (fun o : Option Nat => (o.map Int.ofNat).getD (arg r 2))
  apply same
  intro i hi
  simp only [prefixOK _ _ _ i (List.mem_range.mp hi), Option.getD_some,
             count_correct, enumerated, m, n] at *
  rw [eq]
