import finite.Batch

/- Variable elimination with cost, multiplicity and first input rank.
   The factor interface exposes only the declared coordinates. -/
namespace Elimination
open Batch

def join : Result → Result → Result
  | some (v,n,r), some (w,m,s) => some (v+w,n*m,r+s)
  | _, _ => none

def unit : Result := some (0,1,0)

@[simp] theorem left_zero (y : Result) : join none y = none := rfl
@[simp] theorem right_zero (y : Result) : join y none = none := by cases y <;> rfl
@[simp] theorem left_id (y : Result) : join unit y = y := by cases y <;> simp [join,unit]
@[simp] theorem right_id (y : Result) : join y unit = y := by cases y <;> simp [join,unit]

theorem commutes (x y : Result) : join x y = join y x := by
  cases x <;> cases y <;> simp [join, Int.add_comm, Nat.add_comm, Nat.mul_comm]

theorem combines (x y z : Result) : join (join x y) z = join x (join y z) := by
  cases x <;> cases y <;> cases z <;> simp [join, Int.add_assoc, Nat.add_assoc, Nat.mul_assoc]

theorem distributes (x y z : Result) :
    join (best x y) z = best (join x z) (join y z) := by
  match x,y,z with
  | none,_,_ | _,none,_ | _,_,none => simp
  | some (a,n,r),some (b,m,s),some (c,k,t) =>
    simp only [best, join]
    have add := Nat.add_mul n m k
    grind [join]

theorem factor_out {X : Type} (xs : List X) (f : X → Result) (y : Result) :
    reduce xs (fun x => join (f x) y) = join (reduce xs f) y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reduce, List.foldr_cons] at *
    rw [ih, distributes]

theorem transpose {X Y : Type} (xs : List X) (ys : List Y) (f : X → Y → Result) :
    reduce xs (fun x => reduce ys (f x)) = reduce ys (fun y => reduce xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [reduce,List.foldr_nil]
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  | cons x xs ih =>
    change best _ (reduce xs _) = reduce ys (fun y => best (f x y) (reduce xs _))
    rw [reduce_merge, ih]

def set (x : Env) (i v : Nat) : Env := fun j => if j = i then v else x j
abbrev Grid := Nat → List Nat
abbrev Eval := Env → Result

def sumAt (g : Grid) (i : Nat) (f : Eval) : Eval :=
  fun x => reduce (g i) (fun v => f (set x i v))

def exhaustive (g : Grid) (order : List Nat) (f : Eval) : Eval :=
  order.foldl (fun r i => sumAt g i r) f

theorem order_free (g : Grid) {a b : List Nat} (h : a.Perm b) (nd : a.Nodup) (f : Eval) :
    exhaustive g a f = exhaustive g b f := by
  induction h generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih (List.nodup_cons.mp nd).2 _
  | swap i j tail =>
    have ne : j ≠ i := by simp at nd; exact nd.1.1
    have sw : sumAt g i (sumAt g j f) = sumAt g j (sumAt g i f) := by
      funext x
      unfold sumAt
      rw [transpose]
      congr 1
      funext u
      congr 1
      funext v
      congr 1
      funext k
      unfold set
      grind
    simp only [exhaustive, List.foldl_cons, sw]
  | trans h _ ih1 ih2 => exact (ih1 nd f).trans (ih2 (h.nodup_iff.mp nd) f)

structure Factor where
  tag : Nat
  scope : List Nat
  run : Eval
  reads : ∀ x y, (∀ i ∈ scope, x i = y i) → run x = run y

def evaluate (fs : List Factor) (x : Env) :=
  fs.foldr (fun f r => join (f.run x) r) unit

def involved (i : Nat) (fs : List Factor) := fs.filter fun f => f.scope.contains i
def independent (i : Nat) (fs : List Factor) := fs.filter fun f => !(f.scope.contains i)

theorem split (fs : List Factor) (i : Nat) (x : Env) :
    evaluate fs x = join (evaluate (involved i fs) x) (evaluate (independent i fs) x) := by
  induction fs with
  | nil => exact (left_id unit).symm
  | cons f fs ih =>
    unfold involved independent evaluate at *
    cases h : f.scope.contains i <;> simp only [List.filter_cons, h, ih, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.foldr_cons]
    · rw [← combines, commutes (f.run x), combines]
    · rw [combines]

theorem untouched (fs : List Factor) (i v : Nat) (x : Env) :
    evaluate (independent i fs) (set x i v) = evaluate (independent i fs) x := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    by_cases h : i ∈ f.scope
    · simp [independent,h] at *; exact ih
    · have same := f.reads (set x i v) x (fun j hj => by
        have hn : j ≠ i := by intro eq; exact h (eq ▸ hj)
        simp [set,hn])
      simp [independent,h,evaluate,same] at *
      rw [ih]

def remaining (i : Nat) (fs : List Factor) :=
  (fs.flatMap Factor.scope).filter fun j => j != i

theorem local_eval (fs : List Factor) (x y : Env)
    (agree : ∀ j ∈ fs.flatMap Factor.scope, x j = y j) : evaluate fs x = evaluate fs y := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have same := f.reads x y (fun j h => agree j (by simp [h]))
    specialize ih (fun j h => agree j (by simp [h]))
    simp only [evaluate, List.foldr_cons] at *
    rw [ih, same]

def message (g : Grid) (i : Nat) (fs : List Factor) : Factor where
  tag := 8192+i
  scope := (remaining i fs).eraseDups
  run := sumAt g i (evaluate fs)
  reads := by
    intro x y agree
    unfold sumAt
    congr 1
    funext v
    apply local_eval
    intro j hj
    by_cases h : j = i
    · simp [h,set]
    · simp [set,h,agree j (by simp [remaining,h,hj])]

def step (g : Grid) (i : Nat) (fs : List Factor) :=
  message g i (involved i fs) :: independent i fs

theorem one_step (g : Grid) (i : Nat) (fs : List Factor) :
    evaluate (step g i fs) = sumAt g i (evaluate fs) := by
  funext x
  change join (reduce (g i) (fun v => evaluate (involved i fs) (set x i v)))
              (evaluate (independent i fs) x) = _
  rw [← factor_out]
  unfold sumAt
  congr 1
  funext v
  rw [split fs i, untouched]

theorem eliminates (g : Grid) (order : List Nat) (fs : List Factor) :
    evaluate (order.foldl (fun cur i => step g i cur) fs) =
    exhaustive g order (evaluate fs) := by
  induction order generalizing fs with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, ih, one_step]
    rfl

/- Each active item carries its origin and its scope. Original gates use
   0..4095, costs 4096..8191, and messages 8192 plus the eliminated axis.
   Canonicalize the order of the result axes and the incoming references. -/
abbrev Slot := Nat × List Nat
abbrev Op := Nat × List Nat × List Slot

def slot (f : Factor) : Slot := (f.tag,f.scope)
-- Structural recursion lets the kernel check concrete schedules by reduction.
def insertBy {T : Type} (key : T → Nat) (x : T) : List T → List T
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertBy key x ys

def sortAxes (s : List Nat) := s.foldr (insertBy id) []
def sorted (s : List Slot) := (s.map fun a => (a.1,sortAxes a.2)).foldr (insertBy Prod.fst) []

def trace (n : Nat) : List Nat → List Slot → List Op
  | [], pending => [(n, [], sorted pending)]
  | i :: tail, pending =>
    let used := pending.filter (fun f => f.2.contains i)
    let keep := pending.filter (fun f => !(f.2.contains i))
    let rest := ((used.flatMap Prod.snd).filter (fun j => j != i)).eraseDups
    (i,sortAxes rest,sorted used) :: trace n tail ((8192+i,rest) :: keep)

def executed (n : Nat) (g : Grid) : List Nat → List Factor → List Op
  | [], fs => [(n, [], sorted (fs.map slot))]
  | i :: tail, fs =>
    let used := involved i fs
    (i,sortAxes (message g i used).scope,sorted (used.map slot)) ::
      executed n g tail (step g i fs)

theorem follows (n : Nat) (g : Grid) (order : List Nat) (fs : List Factor) :
    executed n g order fs = trace n order (fs.map slot) := by
  induction order generalizing fs with
  | nil => rfl
  | cons i tail ih =>
    simp only [executed,trace,ih,step,slot,involved,independent,message,remaining,
      List.map_cons,List.filter_map,List.flatMap_map,Function.comp_def]

def accepts (n : Nat) (order : List Nat) (inputs : List Slot) (ops : List Op) : Bool :=
  order.isPerm (List.range n) && decide (trace n order inputs = ops) &&
  inputs.all fun item => item.2.all fun i => i < n

theorem certified (n : Nat) (order : List Nat) (fs : List Factor) (ops : List Op)
    (check : accepts n order (fs.map slot) ops = true) (g : Grid) :
    executed n g order fs = ops ∧
    evaluate (order.foldl (fun cur i => step g i cur) fs) =
      exhaustive g (List.range n) (evaluate fs) := by
  simp only [accepts,Bool.and_eq_true,List.isPerm_iff,decide_eq_true_eq] at check
  rw [follows, check.1.2, eliminates,
      order_free g check.1.1 (check.1.1.nodup_iff.mpr List.nodup_range)]
  exact ⟨rfl,rfl⟩

#print axioms distributes
#print axioms order_free
#print axioms one_step
#print axioms certified
end Elimination
