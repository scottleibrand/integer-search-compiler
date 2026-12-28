import Std

/- A reference semantics for sharing an exhaustive search across local changes.
   Each result is empty or (ordered cost, number of winners, first original rank).
   To maximize, order by the negated cost. All arithmetic here is unbounded. -/
namespace Batch

abbrev Result := Option (Int × Nat × Nat)

def best : Result → Result → Result
  | none, y => y
  | x, none => x
  | some (a,n,r), some (b,m,s) =>
    if a < b then some (a,n,r)
    else if b < a then some (b,m,s)
    else some (a,n+m,min r s)

@[simp] theorem empty_left (x : Result) : best none x = x := rfl
@[simp] theorem empty_right (x : Result) : best x none = x := by cases x <;> rfl

theorem comm (x y : Result) : best x y = best y x := by
  match x,y with
  | none, _ | _, none => simp
  | some (a,n,r), some (b,m,s) =>
    simp only [best]
    grind

theorem assoc (x y z : Result) : best (best x y) z = best x (best y z) := by
  match x,y,z with
  | none, _, _ | _, none, _ | _, _, none => simp
  | some (a,n,r), some (b,m,s), some (c,k,t) =>
    simp only [best]
    grind [best]

theorem exchange (a b c d : Result) :
    best (best a b) (best c d) = best (best a c) (best b d) := by
  rw [assoc, ← assoc b c, comm b c, assoc, assoc]

/-- A rejected key discards the entire bin. A constant shift preserves ties. -/
def shift : Option Int → Result → Result
  | some d, some (v,n,r) => some (v+d,n,r)
  | _, _ => none

@[simp] theorem shift_empty (d : Option Int) : shift d none = none := by cases d <;> rfl

theorem shift_best (d : Option Int) (x y : Result) :
    shift d (best x y) = best (shift d x) (shift d y) := by
  match d,x,y with
  | none, _, _ => rfl
  | _, none, _ | _, _, none => simp
  | some _, some (_,_,_), some (_,_,_) =>
    simp only [best, shift]
    grind [shift]

variable {X K : Type}

def reduce (xs : List X) (f : X → Result) := xs.foldr (fun x r => best (f x) r) none

theorem reduce_merge (xs : List X) (f g : X → Result) :
    reduce xs (fun x => best (f x) (g x)) = best (reduce xs f) (reduce xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reduce, List.foldr_cons] at *
    rw [ih, exchange]

theorem chunks (xs ys : List X) (f : X → Result) :
    reduce (xs ++ ys) f = best (reduce xs f) (reduce ys f) := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    simp only [reduce, List.cons_append, List.foldr_cons] at *
    rw [ih, assoc]

variable [DecidableEq K]

theorem one_bin (ks : List K) (k : K) (v : Result) (nd : ks.Nodup) :
    reduce ks (fun j => if k = j then v else none) = if k ∈ ks then v else none := by
  induction ks with
  | nil => simp [reduce]
  | cons j js ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp nd
    specialize ih rest
    simp only [reduce, List.foldr_cons] at *
    rw [ih]
    by_cases h : k = j
    · subst j; simp [miss]
    · simp [h]

/-- Each row contributes only to the bin selected by its projection. -/
def bins (xs : List X) (key : X → K) (f : X → Result) (k : K) :=
  reduce xs (fun x => if key x = k then f x else none)

theorem fuse (xs : List X) (ks : List K) (key : X → K) (f : X → Result)
    (d : K → Option Int) (nd : ks.Nodup) (cover : ∀ x ∈ xs, key x ∈ ks) :
    reduce ks (fun k => shift (d k) (bins xs key f k)) =
    reduce xs (fun x => shift (d (key x)) (f x)) := by
  induction xs with
  | nil =>
    simp only [bins, reduce, List.foldr_nil, shift_empty]
    induction ks with
    | nil => rfl
    | cons k ks ih => exact ih (List.nodup_cons.mp nd).2 (by simp)
  | cons x xs ih =>
    have eq (k : K) : shift (d k) (bins (x :: xs) key f k) =
        best (if key x = k then shift (d (key x)) (f x) else none)
          (shift (d k) (bins xs key f k)) := by
      simp only [bins, reduce, List.foldr_cons, shift_best]
      by_cases h : key x = k <;> simp [h]
    simp only [eq]
    rw [reduce_merge, one_bin _ _ _ nd, ite_eq_left (cover x (by simp)),
        ih (fun y hy => cover y (by simp [hy]))]
    rfl

/- Structural certificates. A factor ID denotes a table applied to the digits
   on its declared axes. The same ID always denotes the same function.
   A negative direction minimizes the negated score. Direction 0 counts. -/
abbrev Axes := List Nat
abbrev Env := Nat → Nat
abbrev Tables := Nat → List Nat → Int

structure Layout where
  axes : List Axes
  scores : List Nat
  gates : List Nat

structure Query where
  scores : List Nat
  gates : List Nat
  plus : List Nat
  minus : List Nat
  tests : List Nat
  scope : Axes

def axesOf (l : Layout) (i : Nat) := l.axes[i]?.getD []

def accepts (l : Layout) (q : Query) : Bool :=
  ((q.scores ++ q.minus).isPerm (l.scores ++ q.plus) &&
    (q.scores ++ q.minus ++ l.scores ++ q.plus ++ q.gates ++ l.gates ++ q.tests).all
      (fun i => decide (i < l.axes.length))) &&
  q.gates.isPerm (l.gates ++ q.tests) &&
  (q.plus ++ q.minus ++ q.tests).all (fun i =>
    (axesOf l i).all fun j => q.scope.contains j)

def readAt (l : Layout) (t : Tables) (x : Env) (i : Nat) :=
  t i ((axesOf l i).map x)

def total (f : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: is => f i + total f is

theorem total_perm (f : Nat → Int) {s t : List Nat} (p : s.Perm t) :
    total f s = total f t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total, ih]
  | swap => simp only [total]; omega
  | trans _ _ h g => exact h.trans g

theorem total_append (f : Nat → Int) (s t : List Nat) :
    total f (s ++ t) = total f s + total f t := by
  induction s with
  | nil => simp [total]
  | cons _ _ ih => simp only [List.cons_append, total, ih]; omega

def passes (f : Nat → Int) (gs : List Nat) := gs.all (fun i => decide (f i ≠ 0))

def project (scope : Axes) (x : Env) : Env := fun j => if j ∈ scope then x j else 0

def score (l : Layout) (t : Tables) (dir : Int) (rank : Env → Nat)
    (ss gs : List Nat) (x : Env) : Result :=
  let f := readAt l t x
  if passes f gs then some (dir * total f ss, 1, rank x) else none

def delta (l : Layout) (t : Tables) (dir : Int) (q : Query) (k : Env) : Option Int :=
  let f := readAt l t k
  if passes f q.tests then some (dir * (total f q.plus - total f q.minus)) else none

theorem local_read (l : Layout) (t : Tables) (x : Env) (q : Query)
    (check : accepts l q = true) (i : Nat) (hi : i ∈ q.plus ++ q.minus ++ q.tests) :
    readAt l t (project q.scope x) i = readAt l t x i := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at check
  unfold readAt
  congr 1
  exact List.map_congr_left (fun j hj => ite_eq_left (check.2 i hi j hj))

theorem total_congr {f g : Nat → Int} (is : List Nat) (h : ∀ i ∈ is, f i = g i) :
    total f is = total g is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [total, total, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem adjust (l : Layout) (q : Query) (check : accepts l q = true)
    (t : Tables) (dir : Int) (rank : Env → Nat) (x : Env) :
    shift (delta l t dir q (project q.scope x)) (score l t dir rank l.scores l.gates x) =
    score l t dir rank q.scores q.gates x := by
  have same := local_read l t x q check
  simp only [accepts, Bool.and_eq_true, List.isPerm_iff] at check
  have val := total_perm (readAt l t x) check.1.1.1
  rw [total_append, total_append] at val
  have gate : passes (readAt l t x) q.gates =
      (passes (readAt l t x) l.gates && passes (readAt l t (project q.scope x)) q.tests) := by
    apply Bool.eq_iff_iff.mpr
    simp only [passes, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true]
    constructor
    · intro h
      exact ⟨fun i hi => h i (check.1.2.mem_iff.mpr (by simp [hi])), fun i hi => by
        rw [same i (by simp [hi])]
        exact h i (check.1.2.mem_iff.mpr (by simp [hi]))⟩
    · intro h i hi
      rcases List.mem_append.mp (check.1.2.mem_iff.mp hi) with hm|hm
      · exact h.1 i hm
      · rw [← same i (by simp [hm])]
        exact h.2 i hm
  have arithmetic : total (readAt l t x) q.scores = total (readAt l t x) l.scores +
      (total (readAt l t x) q.plus - total (readAt l t x) q.minus) := by omega
  simp only [score, delta, gate, arithmetic, Int.mul_add,
    total_congr q.plus (fun i hi => same i (by simp [hi])),
    total_congr q.minus (fun i hi => same i (by simp [hi]))]
  cases passes (readAt l t x) l.gates <;>
    cases passes (readAt l t (project q.scope x)) q.tests <;> rfl

/-- The key list can enumerate a full projected domain, including empty
    bins, provided it contains each needed key exactly once. -/
theorem certified (l : Layout) (q : Query) (check : accepts l q = true)
    (t : Tables) (dir : Int) (rank : Env → Nat) (xs ks : List Env) [DecidableEq Env]
    (nd : ks.Nodup) (cover : ∀ x ∈ xs, project q.scope x ∈ ks) :
    reduce ks (fun k => shift (delta l t dir q k)
      (bins xs (project q.scope) (score l t dir rank l.scores l.gates) k)) =
    reduce xs (score l t dir rank q.scores q.gates) := by
  rw [fuse xs ks _ _ _ nd cover]
  simp only [adjust l q check t dir rank]

#print axioms assoc
#print axioms chunks
#print axioms fuse
#print axioms certified
end Batch
