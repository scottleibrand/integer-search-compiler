import finite.Batch
import finite.Grid

namespace Scatter
open Batch

/- The first scope digit is most significant. The mathematical grid API
   uses little endian digits. Real table lookups and bins both use these
   same row-major offsets. -/
def sizes (ns : List Nat) (i : Nat) := ns[i]?.getD 0
def shape (ns s : List Nat) := s.reverse.map (sizes ns)
def key (ns s : List Nat) (x : Env) := Grid.rank (shape ns s) (s.reverse.map x)

def assign : List Nat → List Nat → Env
  | i :: is, d :: ds => fun j => if j = i then d else assign is ds j
  | _, _ => fun _ => 0

def row (ns s : List Nat) (k : Nat) :=
  assign s.reverse (Grid.digits (shape ns s) k)

theorem assign_map (s : List Nat) (x : Env) :
    assign s (s.map x) = project s x := by
  induction s with
  | nil => funext i; simp [assign,project]
  | cons j js ih =>
    funext i
    by_cases e : i = j <;> simp [assign,ih,project,e]

theorem bounded (ns s : List Nat) (x : Env) (h : ∀ i ∈ s, x i < sizes ns i) :
    Grid.valid (s.map (sizes ns)) (s.map x) := by
  induction s with
  | nil => trivial
  | cons i is ih =>
    exact ⟨h i (by simp),ih (fun j hj => h j (by simp [hj]))⟩

theorem address (ns s : List Nat) (x : Env) (h : ∀ i ∈ s, x i < sizes ns i) :
    key ns s x < (shape ns s).prod ∧ row ns s (key ns s x) = project s x := by
  have ok := Grid.encode _ _ (bounded ns s.reverse x (by simpa))
  refine ⟨ok.1, ?_⟩
  unfold row key shape
  rw [ok.2, assign_map]
  funext i
  simp [project]

def tables (ns : List Nat) (l : Layout) (data : List (List Int)) : Tables :=
  fun i digits =>
    let slot := Grid.rank (shape ns (axesOf l i)) digits.reverse
    ((data[i]?.getD [])[slot]?).getD 0

abbrev Choices := List (Nat × Int)

def corrections (ns : List Nat) (l : Layout) (q : Query) (t : Tables)
    (start : Nat) : Choices :=
  (List.range (shape ns q.scope).prod).filterMap fun k =>
    (delta l t 1 q (row ns q.scope k)).map (fun d => (start + k,d))

theorem scale (l : Layout) (t : Tables) (dir : Int) (q : Query) (x : Env) :
    (delta l t 1 q x).map (fun v => dir*v) = delta l t dir q x := by
  simp only [delta]
  split <;> simp

theorem sum_choices (l : Layout) (q : Query) (t : Tables) (dir : Int)
    (start : Nat) (keys : List Nat) (read : Nat → Result) (pick : Nat → Env) :
    reduce (keys.filterMap fun k =>
      (delta l t 1 q (pick k)).map (fun d => (start + k,d)))
      (fun r => shift (some (dir*r.2)) (read r.1)) =
    reduce keys (fun k => shift (delta l t dir q (pick k)) (read (start+k))) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    simp only [reduce,List.filterMap_cons,List.foldr_cons] at *
    rw [← scale l t dir q (pick k)]
    cases delta l t 1 q (pick k) <;> simp only [Option.map_none, Option.map_some, List.foldr_cons, ih] <;> rfl

theorem same {A : Type} (xs : List A) (f g : A → Result) (h : ∀ x ∈ xs, f x = g x) :
    reduce xs f = reduce xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [reduce, List.foldr_cons] at *
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Replay the actual filtered list of physical offsets and signed changes.
    Every valid assignment goes to exactly one in-range projected bin.
    Direction can be -1, 0, or 1 with the same correction table. -/
theorem certified (ns : List Nat) (l : Layout) (q : Query) (t : Tables)
    (start : Nat) (cs : Choices) (check : accepts l q = true)
    (agree : corrections ns l q t start = cs)
    (dir : Int) (rank : Env → Nat) (xs : List Env)
    (valid : ∀ x ∈ xs, ∀ i ∈ q.scope, x i < sizes ns i)
    (read : Nat → Result)
    (data : ∀ k < (shape ns q.scope).prod, read (start+k) =
      bins xs (key ns q.scope) (score l t dir rank l.scores l.gates) k) :
    reduce cs (fun r => shift (some (dir*r.2)) (read r.1)) =
      reduce xs (score l t dir rank q.scores q.gates) := by
  rw [← agree,corrections,sum_choices]
  have cover : ∀ x ∈ xs, key ns q.scope x ∈ List.range (shape ns q.scope).prod :=
    fun x hx => List.mem_range.mpr (address ns q.scope x (valid x hx)).1
  have fact := fuse xs _ (key ns q.scope) (score l t dir rank l.scores l.gates)
    (fun k => delta l t dir q (row ns q.scope k)) List.nodup_range cover
  refine Eq.trans ?_ (fact.trans ?_)
  · apply same
    intro k hk
    rw [data k (List.mem_range.mp hk)]
  · apply same
    intro x hx
    rw [(address ns q.scope x (valid x hx)).2,adjust l q check]

abbrev Region := List Nat × Nat
def stop (ns : List Nat) (r : Region) := r.2 + (shape ns r.1).prod
def allocated (ns : List Nat) (cells : Nat) (rs : List Region) :=
  rs.all fun a => decide (stop ns a ≤ cells) && rs.all fun b =>
    decide (a = b ∨ stop ns a ≤ b.2 ∨ stop ns b ≤ a.2)

theorem disjoint (ns : List Nat) (cells : Nat) (rs : List Region)
    (ok : allocated ns cells rs = true) (a b : Region) (ha : a ∈ rs) (hb : b ∈ rs)
    (x y : Env) (hx : ∀ i ∈ a.1, x i < sizes ns i) (hy : ∀ i ∈ b.1, y i < sizes ns i) :
    a.2 + key ns a.1 x < cells ∧
    (a.2 + key ns a.1 x = b.2 + key ns b.1 y → a = b) := by
  simp only [allocated,List.all_eq_true,Bool.and_eq_true,stop] at ok
  have lt := (address _ _ _ hx).1
  have lt' := (address _ _ _ hy).1
  have fit := of_decide_eq_true (ok a ha).1
  have sides := of_decide_eq_true ((ok a ha).2 b hb)
  refine ⟨by omega, fun eq => ?_⟩
  rcases sides with same | lo | hi
  · exact same
  · omega
  · omega

#print axioms disjoint
#print axioms address
#print axioms certified
end Scatter
