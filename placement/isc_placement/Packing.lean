import Std

namespace Packing
abbrev Item := Nat × List Nat

def takeItem : List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | d::ds, c::cs => if d ≤ c then (takeItem ds cs).map ((c-d) :: ·) else none
  | _, _ => none

-- A bin can skip or take each input at most once in file order.
inductive Bin : List Item → List Nat → List Item → Prop where
  | empty {c} : Bin [] c []
  | skip {xs c ys x} : Bin xs c ys → Bin (x::xs) c ys
  | take {xs c ys x rest} : takeItem x.2 c = some rest →
      Bin xs rest ys → Bin (x::xs) c (x::ys)

def price (xs : List Item) := (xs.map Prod.fst).sum

def maxPrice : List Item → List Nat → Nat
  | [], _ => 0
  | x::xs, c =>
    match takeItem x.2 c with
    | none => maxPrice xs c
    | some r => max (maxPrice xs c) (x.1 + maxPrice xs r)

theorem bin_bound {xs c ys} (h : Bin xs c ys) : price ys ≤ maxPrice xs c := by
  induction h with
  | empty => simp [price, maxPrice]
  | skip _ ih =>
    rw [maxPrice]
    split
    · exact ih
    · exact Nat.le_trans ih (Nat.le_max_left _ _)
  | take he _ ih =>
    rw [maxPrice, he]
    simp only [price, List.map_cons, List.sum_cons] at *
    exact Nat.le_trans (Nat.add_le_add_left ih _) (Nat.le_max_right _ _)

def Fits (xs : List Item) (c : List Nat) (bins : List (List Item)) :=
  bins.flatten.Perm xs ∧ ∀ b ∈ bins, Bin xs c b

theorem sumPerm {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem lower {xs c bins} (h : Fits xs c bins) :
    price xs ≤ bins.length * maxPrice xs c := by
  obtain ⟨perm, ok⟩ := h
  have e : price bins.flatten = price xs := sumPerm (perm.map Prod.fst)
  rw [← e]
  clear e perm
  induction bins with
  | nil => simp [price]
  | cons b bs ih =>
    have hb := bin_bound (ok b (by simp))
    have ht := ih (fun y hy => ok y (by simp [hy]))
    simp only [List.flatten_cons, price, List.map_append, List.sum_append,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem minimum {xs c k} (h : (k-1)*maxPrice xs c < price xs)
    {bins} (ok : Fits xs c bins) : k ≤ bins.length := by
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.mul_le_mul_right (maxPrice xs c) (show bins.length ≤ k-1 by omega)
  have := lower ok
  omega

#print axioms minimum

-- Volume-only bound, using the input coordinate j as the price.
def volume (j : Nat) (xs : List Item) := (xs.map fun x => x.2.getD j 0).sum

theorem consume {d c r} (h : takeItem d c = some r) (j : Nat) :
    d.getD j 0 + r.getD j 0 = c.getD j 0 := by
  induction d generalizing c r j with
  | nil =>
    cases c <;> simp [takeItem] at h
    subst r
    simp [List.getD]
  | cons x xs ih =>
    cases c with
    | nil => simp [takeItem] at h
    | cons y ys =>
      rw [takeItem] at h
      split at h
      · cases e : takeItem xs ys with
        | none => simp [e] at h
        | some z =>
          simp [e] at h
          subst r
          cases j with
          | zero => simp [List.getD]; omega
          | succ j => simpa [List.getD] using ih e j
      · contradiction

theorem volume_bound {xs c ys} (h : Bin xs c ys) (j : Nat) :
    volume j ys ≤ c.getD j 0 := by
  induction h with
  | empty => simp [volume]
  | skip _ ih => exact ih
  | take he _ ih =>
    have := consume he j
    simp only [volume, List.map_cons, List.sum_cons] at *
    omega

theorem volume_minimum {xs c k} (j : Nat)
    (h : (k-1)*c.getD j 0 < volume j xs)
    {bins} (ok : Fits xs c bins) : k ≤ bins.length := by
  obtain ⟨perm, ok⟩ := ok
  have e : volume j bins.flatten = volume j xs :=
    sumPerm (perm.map fun x => x.2.getD j 0)
  have total : volume j bins.flatten ≤ bins.length * c.getD j 0 := by
    clear e perm
    induction bins with
    | nil => simp [volume]
    | cons b bs ih =>
      have hb := volume_bound (ok b (by simp)) j
      have ht := ih (fun y hy => ok y (by simp [hy]))
      simp only [List.flatten_cons, volume, List.map_append, List.sum_append,
        List.length_cons, Nat.succ_mul] at *
      omega
  apply Nat.le_of_not_gt
  intro bad
  have := Nat.mul_le_mul_right (c.getD j 0) (show bins.length ≤ k-1 by omega)
  omega

def select : List Item → List Nat → List Bool → Option (List Item)
  | [], _, [] => some []
  | _::xs, c, false::bs => select xs c bs
  | x::xs, c, true::bs => do
    let rest ← takeItem x.2 c
    return x :: (← select xs rest bs)
  | _, _, _ => none

theorem selected {xs c bs ys} (h : select xs c bs = some ys) : Bin xs c ys := by
  induction xs generalizing c bs ys with
  | nil =>
    cases bs <;> simp [select] at h
    subst ys
    exact .empty
  | cons x xs ih =>
    cases bs with
    | nil => simp [select] at h
    | cons b bs =>
      cases b with
      | false => exact .skip (ih (by simpa [select] using h))
      | true =>
        cases e : takeItem x.2 c with
        | none => simp [select, e] at h
        | some r =>
          cases f : select xs r bs with
          | none => simp [select, e, f] at h
          | some z =>
            simp [select, e, f] at h
            subst ys
            exact .take e (ih f)

#print axioms selected
#print axioms volume_minimum

theorem consOK {xs c y ys} (a : Bin xs c y) (b : ∀ z ∈ ys, Bin xs c z) :
    ∀ z ∈ y::ys, Bin xs c z := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | h
  · exact a
  · exact b z h
end Packing

namespace Packing
-- Recompute the bins from host indices. The permutation check also rejects
-- omitted items and assignments outside the host range.
def collect (xs : List Item) (c labels : List Nat) (k : Nat) :=
  (List.range k).map fun h => (select xs c (labels.map (· == h))).getD []

def valid (xs : List Item) (c labels : List Nat) (k : Nat) : Bool :=
  (List.range k).all (fun h => (select xs c (labels.map (· == h))).isSome) &&
  decide ((collect xs c labels k).flatten.Perm xs)

theorem witness {xs c labels k} (h : valid xs c labels k = true) :
    ∃ bins, Fits xs c bins ∧ bins.length = k := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨collect xs c labels k, ⟨h.2, ?_⟩, by simp [collect]⟩
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have good := h.1 i hi
  cases e : select xs c (labels.map (· == i)) with
  | none => simp [e] at good
  | some ys => exact selected e

#print axioms witness
end Packing

namespace Packing
-- Two price systems. If a bin exceeds the second limit, its first
-- price must leave at least 'gap' unused. Item tags encode two prices.
def good (a b gap x y : Nat) : Prop :=
  x ≤ a ∧ (y ≤ b ∨ x + gap ≤ a)

def dualCheck (base a b gap : Nat) : List Item → List Nat → Nat → Nat → Bool
  | [], _, x, y => decide (x ≤ a ∧ (y ≤ b ∨ x + gap ≤ a))
  | i::is, c, x, y =>
    dualCheck base a b gap is c x y &&
    match takeItem i.2 c with
    | none => true
    | some r => dualCheck base a b gap is r (x+i.1/base) (y+i.1%base)

def total (f : Nat → Nat) (xs : List Item) := (xs.map fun i => f i.1).sum

theorem dualBin {base a b gap xs c ys} (h : Bin xs c ys) (x y : Nat)
    (e : dualCheck base a b gap xs c x y = true) :
    good a b gap (x + total (· / base) ys) (y + total (· % base) ys) := by
  induction h generalizing x y with
  | empty => simpa [dualCheck, total, good] using e
  | skip _ ih => exact ih x y (Bool.and_eq_true_iff.mp e).1
  | @take xs c ys i r he _ ih =>
    rw [dualCheck, he] at e
    have := ih (x+i.1/base) (y+i.1%base) (Bool.and_eq_true_iff.mp e).2
    simpa [total, Nat.add_assoc] using this

theorem dualLower {base a b gap xs c bins}
    (e : dualCheck base a b gap xs c 0 0 = true) (ok : Fits xs c bins) :
    good (bins.length*a) (bins.length*b) gap
      (total (· / base) xs) (total (· % base) xs) := by
  obtain ⟨p, ok⟩ := ok
  have eq (f : Nat → Nat) : total f bins.flatten = total f xs :=
    sumPerm (p.map fun i => f i.1)
  rw [← eq, ← eq (· % base)]
  clear eq p
  induction bins with
  | nil => simp [good, total]
  | cons y ys ih =>
    have hy := dualBin (ok y (by simp)) 0 0 e
    have ht := ih (fun z hz => ok z (by simp [hz]))
    simp only [good, List.flatten_cons, total, List.map_append, List.sum_append,
      List.length_cons, Nat.succ_mul] at *
    omega

theorem dualMinimum {base a b gap xs c k}
    (e : dualCheck base a b gap xs c 0 0 = true)
    (ha : (k-1)*a < total (· / base) xs + gap)
    (hb : (k-1)*b < total (· % base) xs)
    {bins} (ok : Fits xs c bins) : k ≤ bins.length := by
  have h := dualLower e ok
  unfold good at h
  apply Nat.le_of_not_gt
  intro bad
  have t : bins.length ≤ k-1 := by omega
  have := Nat.mul_le_mul_right a t
  have := Nat.mul_le_mul_right b t
  omega

#print axioms dualMinimum
end Packing

namespace Packing

-- A grouped witness avoids scanning the entire fleet once per host.
def loadsFit : List Item → List Nat → Bool
  | [], _ => true
  | i::is, c => match takeItem i.2 c with
    | some r => loadsFit is r
    | none => false

theorem binSublist {xs ys : List Item} {c} (p : ys.Sublist xs)
    (h : loadsFit ys c = true) : Bin xs c ys := by
  induction p generalizing c with
  | slnil => exact .empty
  | cons _ _ ih => exact .skip (ih h)
  | cons_cons i _ ih =>
    cases e : takeItem i.2 c with
    | none => simp [loadsFit, e] at h
    | some r => exact .take e (ih (by simpa [loadsFit, e] using h))

theorem grouped {bins : List (List Item)} {c}
    (h : bins.all (fun b => loadsFit b c) = true) : Fits bins.flatten c bins :=
  ⟨List.Perm.refl _, fun _ hb => binSublist (List.sublist_flatten_of_mem hb)
    (List.all_eq_true.mp h _ hb)⟩

#print axioms grouped
end Packing

namespace Packing
-- Split costly single-bin searches across kernel declarations.
theorem fork {i : Item} {is c r b t} (e : takeItem i.2 c = some r)
    (priceOK : i.1 + t ≤ b) (skip : maxPrice is c ≤ b)
    (take : maxPrice is r ≤ t) : maxPrice (i::is) c ≤ b := by
  rw [maxPrice, e]
  simp only [Nat.max_le]
  omega

theorem skipItem {i : Item} {is c b} (e : takeItem i.2 c = none)
    (skip : maxPrice is c ≤ b) : maxPrice (i::is) c ≤ b := by
  rw [maxPrice, e]
  exact skip

theorem boundedMinimum {xs c k d}
    (bound : maxPrice xs c ≤ d) (h : (k-1)*d < price xs)
    {bins} (ok : Fits xs c bins) : k ≤ bins.length :=
  minimum (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) h) ok

#print axioms boundedMinimum
end Packing
