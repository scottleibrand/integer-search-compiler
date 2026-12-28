import Std

/- Fixed-size submultisets. Each entry of totals records one allocation,
   including repetitions of equal totals. Never enumerate these lists at runtime.
   Base-B packing is exact and deterministic, with no probabilistic testing. -/
namespace ISC.Multisets

-- All choices 0,...,c for one more coordinate.
def spread : Nat → List Nat → List Nat
  | 0, xs => xs
  | c+1, xs => xs ++ (spread c xs).map Nat.succ

def totals : List Nat → List Nat
  | [] => [0]
  | c::cs => spread c (totals cs)

def pack (B : Nat) : List Nat → Nat
  | [] => 0
  | t::ts => B^t + pack B ts

def encode (B : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + B * encode B xs

def digit (B : Nat) : Nat → Nat → Nat
  | 0, z => z % B
  | k+1, z => digit B k (z / B)

def down : List Nat → List Nat
  | [] => []
  | 0::xs => down xs
  | (a+1)::xs => a :: down xs

theorem lower (xs : List Nat) (B k : Nat) :
    pack B xs = xs.count 0 + B * pack B (down xs) ∧
    (down xs).count k = xs.count (k+1) ∧ (down xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [down, pack]
  | cons x xs ih =>
    obtain ⟨e, h, l⟩ := ih
    cases x <;> simp [down, List.count_cons, pack, Nat.pow_succ', Nat.mul_add, e, h] <;> omega

theorem extract (B k : Nat) (xs : List Nat) (h : xs.length < B) :
    digit B k (pack B xs) = xs.count k := by
  induction k generalizing xs with
  | zero =>
    rw [digit, (lower xs B 0).1, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt List.count_le_length h)]
  | succ k ih =>
    obtain ⟨e,p,q⟩ := lower xs B k
    rw [digit, e, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (Nat.lt_of_le_of_lt List.count_le_length h),
        Nat.zero_add, ih _ (by omega), p]

def coeff : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, k+1 => coeff xs k

theorem unpack (B k : Nat) (xs : List Nat) (b : 0 < B) (h : ∀ x ∈ xs, x < B) :
    digit B k (encode B xs) = coeff xs k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [digit, encode, coeff]
    | cons x xs =>
      rw [digit, encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h _ (by simp)), coeff]
  | succ k ih =>
    cases xs with
    | nil =>
      rw [digit, encode, Nat.zero_div]
      exact ih [] (by simp)
    | cons x xs =>
      rw [digit, encode, Nat.add_mul_div_left _ _ b,
          Nat.div_eq_of_lt (h _ (by simp)), Nat.zero_add, coeff]
      exact ih _ (fun a ha => h a (by simp [ha]))

def geom (B : Nat) : Nat → Nat
  | 0 => 1
  | c+1 => 1 + B * geom B c

def factors (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | c::cs => f c * factors f cs

theorem pack_append (xs ys : List Nat) (B : Nat) :
    pack B (xs ++ ys) = pack B xs + pack B ys := by
  induction xs <;> simp_all [pack, Nat.add_assoc]

theorem pack_succ (xs : List Nat) (B : Nat) :
    pack B (xs.map Nat.succ) = B * pack B xs := by
  induction xs <;> simp_all [pack, Nat.pow_succ', Nat.mul_add]

theorem spread_value (c B : Nat) (xs : List Nat) :
    pack B (spread c xs) = geom B c * pack B xs ∧
    (spread c xs).length = (c+1)*xs.length := by
  induction c with
  | zero => simp [spread, geom]
  | succ c ih =>
    simp only [spread, geom, pack_append, pack_succ, ih.1, ih.2, List.length_append,
      List.length_map, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact ⟨trivial, by omega⟩

theorem product (cs : List Nat) (B : Nat) :
    pack B (totals cs) = factors (geom B) cs ∧
    (totals cs).length = factors Nat.succ cs := by
  induction cs with
  | nil => simp [totals, factors, pack]
  | cons c cs ih =>
    simp only [totals, factors, (spread_value c B (totals cs)).1,
      (spread_value c B (totals cs)).2, ih.1, ih.2]
    simp

theorem cancelGeom (c B : Nat) (h : 1 < B) :
    geom B c * (B-1) = B^(c+1)-1 := by
  induction c with
  | zero => simp [geom]
  | succ c ih =>
    have h' := Nat.pow_pos (n := c+1) (a := B) (by omega)
    rw [geom, Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ih, Nat.mul_sub,
        Nat.mul_one, Nat.pow_succ' (n := c+1)]
    have := Nat.mul_le_mul_left B (show 1 ≤ B^(c+1) from h')
    rw [Nat.mul_one] at this
    omega

theorem identity (cs : List Nat) (B : Nat) (h : 1 < B) :
    pack B (totals cs) * (B-1)^cs.length = factors (fun c => B^(c+1)-1) cs := by
  rw [(product cs B).1]
  induction cs with
  | nil => simp [factors]
  | cons c cs ih =>
    rw [factors, factors, List.length_cons, Nat.pow_succ', Nat.mul_assoc,
        ← Nat.mul_assoc (factors (geom B) cs), Nat.mul_comm _ (B-1),
        Nat.mul_assoc (B-1), ih, ← Nat.mul_assoc, cancelGeom c B h]

-- Arbitrary external proposals. The check authenticates every coefficient.
theorem accepted (cs row : List Nat) (B : Nat) (h : 1 < B)
    (mass : factors Nat.succ cs < B) (small : ∀ v ∈ row, v < B)
    (ok : encode B row * (B-1)^cs.length = factors (fun c => B^(c+1)-1) cs)
    (k : Nat) : coeff row k = (totals cs).count k := by
  have eq : encode B row = pack B (totals cs) :=
    Nat.mul_right_cancel (Nat.pow_pos (by omega)) (ok.trans (identity cs B h).symm)
  rw [← unpack B k row (by omega) small, eq, extract]
  rw [(product cs B).2]
  exact mass

theorem reorder {a b : List Nat} (p : a.Perm b) (k : Nat) :
    (totals a).count k = (totals b).count k := by
  let B := (totals a).length + (totals b).length + 1
  have eq (f : Nat → Nat) : factors f a = factors f b := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [factors, ih]
    | swap => simp only [factors]; rw [Nat.mul_left_comm]
    | trans _ _ ih jh => exact ih.trans jh
  rw [← extract B k _ (by unfold B; omega), ← extract B k (totals b) (by unfold B; omega),
      (product a B).1, (product b B).1, eq]

abbrev Series := Nat → Int
def histogram (cs : List Nat) : Series := fun k => (totals cs).count k

def prefixSum (f : Series) : Series
  | 0 => f 0
  | k+1 => f (k+1) + prefixSum f k

def shift (f : Series) : Nat → Series
  | 0, k => f k
  | _+1, 0 => 0
  | c+1, k+1 => shift f c k

def diff (c : Nat) (f : Series) : Series := fun k => f k - shift f (c+1) k

theorem shifted (c k : Nat) (f : Series) :
    shift f c k = if c ≤ k then f (k-c) else 0 := by
  induction c generalizing k with
  | zero => simp [shift]
  | succ c ih => cases k <;> simp [shift, ih]

theorem sumShift (c : Nat) (f : Series) :
    prefixSum (shift f c) = shift (prefixSum f) c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    funext k
    cases k with
    | zero => rfl
    | succ k =>
      rw [shift, ← ih]
      induction k with
      | zero => simp [prefixSum, shift]
      | succ k ih' =>
        rw [prefixSum, ih', shift]
        rfl

theorem sumDiff (c : Nat) (f : Series) :
    prefixSum (diff c f) = diff c (prefixSum f) := by
  have aux (g : Series) (k : Nat) :
      prefixSum (fun i => f i - g i) k = prefixSum f k - prefixSum g k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [prefixSum, ih]; omega
  funext k
  unfold diff
  rw [aux, sumShift]

theorem oneMore (c : Nat) (cs : List Nat) :
    histogram (c::cs) = diff c (prefixSum (histogram cs)) := by
  have next (xs : List Nat) (k : Nat) :
      (xs.map Nat.succ).count (k+1) = xs.count k := by
    induction xs <;> simp_all [List.count_cons]
  have zero (xs : List Nat) : (xs.map Nat.succ).count 0 = 0 := by
    induction xs <;> simp_all
  funext k
  induction c generalizing k with
  | zero =>
    change histogram cs k = _
    cases k <;> simp [diff, shift, prefixSum]
  | succ c ih =>
    cases k with
    | zero => simp [histogram, totals, spread, zero, diff, prefixSum, shift]
    | succ k =>
      have e : histogram ((c+1) :: cs) (k+1) =
          histogram cs (k+1) + histogram (c::cs) k := by
        simp only [histogram, totals, spread, List.count_append, next, Int.natCast_add]
      rw [e, ih]
      simp only [diff, shift, prefixSum]
      omega

def prefixes : Nat → Series → Series
  | 0, f => f
  | m+1, f => prefixSum (prefixes m f)

def correct : List Nat → Series → Series
  | [], f => f
  | c::cs, f => diff c (correct cs f)

theorem commute (cs : List Nat) (f : Series) :
    prefixSum (correct cs f) = correct cs (prefixSum f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [correct, sumDiff, ih, correct]

-- Every query with the same common factors and residual dimension shares
-- the same table, even when every input multiset and cutoff is different.
theorem sharing (base extra : List Nat) :
    histogram (extra ++ base) =
    correct extra (prefixes extra.length (histogram base)) := by
  induction extra with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, oneMore, ih, commute, List.length_cons, prefixes, correct]

theorem truncated (base : List Nat) (k : Nat) (t : Nat) (h : t ≤ k) :
    histogram (base.map (min k)) t = histogram base t := by
  induction base generalizing t with
  | nil => rfl
  | cons c cs ih =>
    have same (v : Nat) (hv : v ≤ k) :
        prefixSum (histogram (cs.map (min k))) v = prefixSum (histogram cs) v := by
      induction v with
      | zero => exact ih _ hv
      | succ v e => rw [prefixSum, prefixSum, ih _ hv, e (by omega)]
    rw [List.map_cons, oneMore, oneMore]
    simp only [diff, shifted, same t h]
    by_cases e : c < k
    · rw [Nat.min_eq_right (by omega : c ≤ k), same _ (by omega)]
    · simp [Nat.min_eq_left (by omega : k ≤ c), show ¬k+1 ≤ t by omega,
        show ¬c+1 ≤ t by omega]

theorem local_read (extra : List Nat) (m k : Nat) (f g : Series)
    (same : ∀ j ≤ k, f j = g j) :
    correct extra (prefixes m f) k = correct extra (prefixes m g) k := by
  induction extra generalizing k with
  | nil =>
    rw [correct, correct]
    induction m generalizing k with
    | zero => exact same _ (Nat.le_refl _)
    | succ m ih =>
      rw [prefixes, prefixes]
      induction k with
      | zero => exact ih _ same
      | succ k hk =>
        rw [prefixSum, prefixSum, ih _ same, hk (fun j hj => same j (by omega))]
  | cons c cs ih =>
    simp only [correct, diff, shifted, ih k same]
    rw [ih (k-(c+1)) (fun j hj => same j (by omega))]

-- Invert a single difference by summing the finite progression ending at k.
def undo (c : Nat) (f : Series) (k : Nat) : Int :=
  if c < k then f k + undo c f (k-(c+1)) else f k
termination_by k

theorem undo_correct (c : Nat) (f : Series) (k : Nat) : undo c (diff c f) k = f k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [undo]
    split
    · next h =>
      rw [ih _ (by omega)]
      simp [diff, shifted, show c+1 ≤ k by omega]
    · simp [diff, shifted, show ¬c+1 ≤ k by omega]

theorem diff_commute (a b : Nat) (f : Series) :
    diff a (diff b f) = diff b (diff a f) := by
  funext k
  simp only [diff, shifted]
  rw [Nat.sub_sub, Nat.sub_sub, Nat.add_comm (a+1) (b+1)]
  all_goals (repeat' split) <;> omega

theorem pass (cs : List Nat) (a : Nat) (f : Series) :
    correct cs (diff a f) = diff a (correct cs f) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [correct, ih, diff_commute c a, correct]

-- removed and added are read in reverse order in Python. The permutation
-- assumptions below suffice for any order of the two multisets.
def recover : List Nat → List Nat → Series → Series
  | [], added, f => correct added f
  | c::cs, added, f => undo c (recover cs added f)

theorem invert (removed added : List Nat) (f : Series) :
    recover removed added (correct removed f) = correct added f := by
  induction removed generalizing f with
  | nil => rfl
  | cons c cs ih =>
    rw [correct, ← pass, recover, ih, pass]
    exact funext (undo_correct c _)

theorem same_hist {a b : List Nat} (p : a.Perm b) : histogram a = histogram b :=
  funext (fun k => by simp [histogram, reorder p])

theorem anchor (base query common removed added : List Nat)
    (old : base.Perm (removed ++ common)) (new : query.Perm (added ++ common))
    (width : removed.length = added.length) :
    recover removed added (histogram base) = histogram query := by
  rw [same_hist old, same_hist new, sharing, sharing, width, invert]

theorem recover_local (removed added : List Nat) (k : Nat) (f g : Series)
    (same : ∀ j ≤ k, f j = g j) :
    recover removed added f k = recover removed added g k := by
  induction removed generalizing k with
  | nil => exact local_read added 0 k f g same
  | cons c cs ih =>
    rw [recover, recover]
    induction k using Nat.strongRecOn with
    | ind k hk =>
      conv => rhs; rw [undo]
      rw [undo, ih k same]
      split
      · rw [hk _ (by omega) (fun j hj => same _ (by omega))]
      · rfl

-- Combining independent proposal verification, truncation and reuse.
def Valid (base row : List Nat) (B : Nat) : Prop :=
  1 < B ∧ factors Nat.succ base < B ∧ (∀ v ∈ row, v < B) ∧
  encode B row * (B-1)^base.length = factors (fun c => B^(c+1)-1) base

theorem trusted (base row : List Nat) (B t : Nat)
    (ok : Valid (base.map (min t)) row B) (j : Nat) (h : j ≤ t) :
    (coeff row j : Int) = histogram base j := by
  obtain ⟨b,m,s,e⟩ := ok
  rw [accepted _ row B b m s e j, ← truncated base t j h]
  rfl

theorem checkedAnchor (base query common removed added row : List Nat) (B k t : Nat)
    (old : base.Perm (removed ++ common)) (new : query.Perm (added ++ common))
    (width : removed.length = added.length) (bound : k ≤ t)
    (ok : Valid (base.map (min t)) row B) :
    recover removed added (fun i => coeff row i) k = histogram query k := by
  rw [recover_local removed added k _ (histogram base)
    (fun j h => trusted base row B t ok j (by omega)), anchor base query common _ _ old new width]

theorem checkedShared (base query extra row : List Nat) (B k t : Nat)
    (p : query.Perm (extra ++ base)) (bound : k ≤ t)
    (ok : Valid (base.map (min t)) row B) :
    correct extra (prefixes extra.length (fun i => coeff row i)) k = histogram query k := by
  rw [local_read extra extra.length k _ (histogram base)
    (fun j h => trusted base row B t ok j (by omega)), same_hist p, sharing]

-- Pascal's recurrence for binomial(k+d-1, d-1), d positive.
def bars : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, k+1 => bars d (k+1) + bars (d+1) k

theorem free (d k : Nat) :
    prefixes (d+1) (histogram []) k = bars d k := by
  induction d generalizing k with
  | zero =>
    induction k with
    | zero => simp [prefixes, prefixSum, histogram, totals, bars]
    | succ k ih =>
      simp only [prefixes] at ih ⊢
      rw [prefixSum, ih]
      simp [histogram, totals, bars]
  | succ d ih =>
    induction k with
    | zero =>
      rw [prefixes, prefixSum, ih]
      cases d <;> simp [bars]
    | succ k hk =>
      rw [prefixes, prefixSum, ih, ← prefixes, hk, bars]

theorem inactive (tail : List Nat) (f : Series) (k : Nat)
    (h : ∀ c ∈ tail, k ≤ c) : correct tail f k = f k := by
  induction tail with
  | nil => rfl
  | cons c cs ih =>
    have := h c (by simp)
    simp [correct, diff, shifted, show ¬c+1 ≤ k by omega, ih (fun a ha => h a (by simp [ha]))]

theorem sparse (query short tail : List Nat) (d k : Nat)
    (p : query.Perm (tail ++ short)) (width : query.length = d+1)
    (h : ∀ c ∈ tail, k ≤ c) :
    histogram query k = correct short (bars d) k := by
  have append (f : Series) : correct (tail ++ short) f = correct tail (correct short f) := by
    clear p h
    induction tail with
    | nil => rfl
    | cons c cs ih => rw [List.cons_append, correct, ih, correct]
  have e := sharing [] (tail ++ short)
  rw [List.append_nil, ← p.length_eq, width, append, funext (free d)] at e
  rw [same_hist p, e, inactive tail _ k h]

-- Reversing the contribution of each coordinate maps size k to total-k.
theorem last (c : Nat) (xs : List Nat) :
    spread (c+1) xs = spread c xs ++ xs.map (fun x => x+(c+1)) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [spread, ih, List.map_append, ← List.append_assoc,
        List.map_map]
    rw [← ih]
    rfl

theorem flipSpread (c t : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ t) :
    ((spread c xs).map (fun x => t+c-x)).Perm
      (spread c (xs.map (fun x => t-x))) := by
  have bound (n : Nat) : ∀ x ∈ spread n xs, x ≤ t+n := by
    induction n with
    | zero => exact h
    | succ n step =>
      intro x hx
      rcases List.mem_append.mp hx with a | b
      · have := h x a; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp b
        have := step y hy
        omega
  induction c with
  | zero => exact List.Perm.refl _
  | succ c ih =>
    rw [last, List.map_append, List.map_map, spread]
    apply List.Perm.trans List.perm_append_comm
    apply List.Perm.append
    · apply List.Perm.of_eq
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      omega
    · apply List.Perm.trans _ (ih.map Nat.succ)
      rw [List.map_map]
      apply List.Perm.of_eq
      apply List.map_congr_left
      intro x hx
      have := bound c x hx
      simp only [Function.comp_apply]
      omega

theorem support (cs : List Nat) : ∀ x ∈ totals cs, x ≤ cs.sum := by
  induction cs with
  | nil => simp [totals]
  | cons c cs ih =>
    rw [totals, List.sum_cons]
    induction c with
    | zero => simpa [spread] using ih
    | succ c hc =>
      intro x hx
      rcases List.mem_append.mp hx with a | b
      · have := ih x a; omega
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp b
        have := hc y hy
        omega

theorem flipTotals (cs : List Nat) :
    ((totals cs).map (fun x => cs.sum-x)).Perm (totals cs) := by
  induction cs with
  | nil => exact List.Perm.refl _
  | cons c cs ih =>
    rw [totals, List.sum_cons, Nat.add_comm]
    apply (flipSpread c cs.sum (totals cs) (support cs)).trans
    induction c with
    | zero => exact ih
    | succ c hc =>
      conv => rhs; rw [spread]
      rw [spread]
      exact ih.append (hc.map Nat.succ)

theorem reflect (cs : List Nat) (k : Nat) (h : k ≤ cs.sum) :
    histogram cs (cs.sum-k) = histogram cs k := by
  have aux (xs : List Nat) (ok : ∀ x ∈ xs, x ≤ cs.sum) :
      (xs.map (fun x => cs.sum-x)).count (cs.sum-k) = xs.count k := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have := ok x (by simp)
      simp only [List.map_cons, List.count_cons, beq_iff_eq,
        ih (fun y hy => ok y (by simp [hy])), show (cs.sum-x = cs.sum-k) ↔ x = k by omega]
  unfold histogram
  rw [← (flipTotals cs).count_eq (cs.sum-k), aux _ (support cs)]

#print axioms checkedAnchor
#print axioms checkedShared
#print axioms reflect
#print axioms sparse
end ISC.Multisets
