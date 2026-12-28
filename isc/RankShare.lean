-- At scores through last, an axis at least last is indistinguishable
-- from any larger one. None denotes the entire unbounded class.
abbrev Axis := Option Nat

def axis (a last : Nat) : Axis := if a < last then some a else none

def shape (r : Request) (len : Nat) : (Axis × Axis) × Nat :=
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  ((axis (min m n) (len-1), axis (max m n) (len-1)), len)

def prepare (key : Axis × Axis) (len : Nat) : Array Nat :=
  table (key.1.getD (len-1)) (key.2.getD (len-1)) len

theorem axis_eq (a len w i : Nat) (hw : len ≤ w) (hi : i < len) :
    min ((axis a (len-1)).getD (w-1)) i = min a i := by
  unfold axis
  split <;> simp only [Option.getD_some, Option.getD_none] <;> omega

theorem read_ok (r : Request) (len w i : Nat) (hw : len ≤ w) (hi : i < len) :
    (prepare (shape r len).1 w)[i]?.getD 0 =
      raw (arg r 0).toNat (arg r 1).toNat i := by
  let m := (arg r 0).toNat
  let n := (arg r 1).toNat
  have eq : words (min m n) (max m n) i = words m n i := by
    by_cases h : m ≤ n
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    · rw [Nat.min_eq_right (by omega : n ≤ m), Nat.max_eq_left (by omega : n ≤ m), swap]
  simp only [prepare, shape, prefixOK _ _ _ i (by omega : i < w),
    Option.getD_some, count_correct, enumerated]
  rw [← clipBoth _ _ i, axis_eq _ _ _ _ hw hi, axis_eq _ _ _ _ hw hi, clipBoth]
  exact eq

-- When the answers depend on the larger axis but only single shifts are
-- possible, an unrestricted table is still common to all these requests.
def corrected (r : Request) (len : Nat) : Prop :=
  let n := max (arg r 0).toNat (arg r 1).toNat
  n < len-1 ∧ len-1 ≤ 2*n+2

instance (r : Request) (len : Nat) : Decidable (corrected r len) := by
  unfold corrected
  infer_instance

def sharedShape (r : Request) (len : Nat) : (Axis × Axis) × Nat :=
  if corrected r len then
    ((some (min (arg r 0).toNat (arg r 1).toNat), none), len)
  else shape r len

def readShared (r : Request) (len : Nat) (data : Array Nat) (i : Nat) : Nat :=
  if corrected r len then
    let m := (arg r 0).toNat
    let n := (arg r 1).toNat
    adjusted data (min m n) (max m n) i
  else data[i]?.getD 0

theorem shared_ok (r : Request) (len w i : Nat) (hw : (sharedShape r len).2 ≤ w)
    (hi : i < len) :
    readShared r len (prepare (sharedShape r len).1 w) i =
      raw (arg r 0).toNat (arg r 1).toNat i := by
  unfold sharedShape at hw ⊢
  unfold readShared
  by_cases h : corrected r len
  · simp only [h, ↓reduceIte, prepare, Option.getD_some, Option.getD_none, enumerated] at hw ⊢
    unfold corrected at h
    dsimp only at h
    cases w with
    | zero => omega
    | succ v =>
      rw [Nat.add_sub_cancel, adjust_ok _ _ _ _ (by omega) (by omega)]
      by_cases lt : (arg r 0).toNat ≤ (arg r 1).toNat
      · rw [Nat.min_eq_left lt, Nat.max_eq_right lt]
      · have ge := Nat.le_of_not_ge lt
        rw [Nat.min_eq_right ge, Nat.max_eq_left ge, swap]
  · simp only [h, ↓reduceIte] at hw ⊢
    exact read_ok r len w i hw hi
