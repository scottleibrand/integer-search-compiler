import Std

/- A list records which labels have appeared. In a regular row the empty
   choice has weight e and each singleton choice has the same weight w. -/
namespace Coverage

def picks (f : List Bool → Nat) : List Bool → Nat
  | [] => 0
  | b :: bs => f (true :: bs) + picks (fun ys => f (b :: ys)) bs

theorem remaining (bs : List Bool) :
    bs.count false = bs.length - bs.count true := by
  have h : bs.count false + bs.count true = bs.length := by
    induction bs with
    | nil => simp
    | cons b bs ih => cases b <;> simp <;> omega
  omega

theorem collapse (bs : List Bool) (f : Nat → Nat) :
    picks (fun ys => f (ys.count true)) bs =
      bs.count true * f (bs.count true) + bs.count false * f (bs.count true + 1) := by
  induction bs generalizing f with
  | nil => simp [picks]
  | cons b bs ih =>
    cases b
    · have h := ih f
      simp [picks, Nat.add_mul, h]
      omega
    · have h := ih (fun j => f (j+1))
      simp [picks, Nat.add_mul, h]
      omega

def row (e w : Nat) (f : List Bool → Nat) (bs : List Bool) :=
  e * f bs + w * picks f bs

theorem step (bs : List Bool) (e w : Nat) (f : Nat → Nat) :
    row e w (fun ys => f (ys.count true)) bs =
      (e + w * bs.count true) * f (bs.count true) +
        w * (bs.length - bs.count true) * f (bs.count true + 1) := by
  unfold row
  rw [collapse, remaining]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

def full (f : Nat → Nat) : List (Nat × Nat) → List Bool → Nat
  | [], bs => f (bs.count true)
  | (e,w) :: rs, bs => row e w (full f rs) bs

def bySize (k : Nat) (f : Nat → Nat) : List (Nat × Nat) → Nat → Nat
  | [], j => f j
  | (e,w) :: rs, j => (e + w*j) * bySize k f rs j +
                         w*(k-j) * bySize k f rs (j+1)

-- Each step preserves length. Strengthen the induction to arbitrary length-dependent payoffs.
theorem picks_length (bs : List Bool) (f g : List Bool → Nat)
    (h : ∀ ys, ys.length = bs.length → f ys = g ys) : picks f bs = picks g bs := by
  induction bs generalizing f g with
  | nil => rfl
  | cons b bs ih =>
    simp only [picks]
    rw [h (true :: bs) rfl]
    congr 1
    apply ih
    intro ys eq
    apply h
    simp [eq]

theorem exact (rs : List (Nat × Nat)) (f : Nat → Nat) (bs : List Bool) :
    full f rs bs = bySize bs.length f rs (bs.count true) := by
  induction rs generalizing bs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨e,w⟩ := r
    let g := bySize bs.length f rs
    have h : full f ((e,w)::rs) bs = row e w (fun ys => g (ys.count true)) bs := by
      simp only [full, row]
      rw [ih bs]
      have hp := picks_length bs (full f rs) (fun ys => g (ys.count true)) (by
        intro ys eq
        rw [ih ys, eq])
      rw [hp]
    rw [h, step]
    rfl

#print axioms exact
end Coverage

namespace Coverage

/- Split a partial union into labeled positions and anonymous positions. A
   future row consists of weighted choices on the labeled part and one common
   weight w for each singleton in the anonymous part. The empty choice can
   be encoded by the identity transition on the labeled part. -/
variable {α : Type}

def tagged (actions : List (Nat × (α → α))) (f : α → List Bool → Nat)
    (a : α) (bs : List Bool) :=
  (actions.map fun (n,t) => n * f (t a) bs).sum

theorem tagged_eq (actions : List (Nat × (α → α))) (f : α → List Bool → Nat)
    (a : α) (x y : List Bool) (eq : ∀ z, f z x = f z y) :
    tagged actions f a x = tagged actions f a y := by
  simp [tagged,eq]

/-- If all other continuations see only the anonymous count, one more
    weighted row has the same property. Applies with arbitrary live state. -/
theorem anonymous_step (actions : List (Nat × (α → α))) (w : Nat)
    (f : α → Nat → Nat) (a : α) (x y : List Bool)
    (len : x.length = y.length) (eq : x.count true = y.count true) :
    tagged actions (fun b bs => f b (bs.count true)) a x +
      w * picks (fun bs => f a (bs.count true)) x =
    tagged actions (fun b bs => f b (bs.count true)) a y +
      w * picks (fun bs => f a (bs.count true)) y := by
  rw [collapse x (f a), collapse y (f a), remaining x, remaining y, len, eq]
  exact congrArg (· + _) (tagged_eq _ _ _ x y (by simp [eq]))

/-- When the next live set shrinks, reclassify the identical newly retired
    positions in both representatives. -/
theorem retire (fresh x y : List Bool)
    (len : x.length = y.length) (eq : x.count true = y.count true) :
    (fresh ++ x).length = (fresh ++ y).length ∧
      (fresh ++ x).count true = (fresh ++ y).count true := by
  simp [List.count_append,len,eq]

#print axioms anonymous_step
#print axioms retire
end Coverage

namespace Coverage

/-- At each label, the first bit records the fixed union, the second
    the union of all other choices. Deleting the fixed labels leaves
    exactly the additional hits in this assignment. -/
theorem partitionHits (xs : List (Bool × Bool)) :
    (xs.map fun x => x.1 || x.2).count true =
    (xs.map Prod.fst).count true +
    (xs.map fun x => !x.1 && x.2).count true := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> simp <;> omega

/-- For any remaining calculation on a projected mask, grouping original
    choices with that projection preserves their weighted contribution. -/
theorem projectWeights (w : Nat) (ws : List Nat) (rest : Nat) :
    (ws.map (fun n => w * (n * rest))).sum = w * (ws.sum * rest) := by
  induction ws with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_mul, Nat.mul_add]

#print axioms partitionHits
#print axioms projectWeights
end Coverage
