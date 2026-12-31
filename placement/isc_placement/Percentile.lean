/-! End limits that may be exceeded at some time steps. A percentile is such a limit. -/
namespace Percentile

/-- Loads of a host at the time steps that count, and those of the VMs that come and go. The percentile lies `part`/`whole` of the way from the
highest load once `most` are left out to the one above it. `low` and `high` are claimed to be at least those two, and `limit` is that of the percentile times `whole`. -/
structure Rule where
  start : List Int
  come : List (List Int)
  go : List (List Int)
  low : Int
  most : Nat
  high : Int
  part : Nat
  whole : Nat
  limit : Int

def Rule.loads (r : Rule) : List Int :=
  r.go.foldl (List.zipWith (· - ·)) (r.come.foldl (List.zipWith (· + ·)) r.start)

/-- The loads from the highest to the lowest. -/
def Rule.sorted (r : Rule) : List Int := r.loads.mergeSort (fun a b => decide (b ≤ a))

/-- The percentile times `whole`. With `part` 0 it is by nearest rank: the highest load once the `most` highest are left out. The default is for
a list that is too short, which `ok` does not accept. -/
def Rule.value (r : Rule) : Int :=
  (r.whole - r.part : Nat) * r.sorted[r.most]?.getD 0 + r.part * r.sorted[r.most - 1]?.getD 0

/-- What the kernel counts. -/
def Rule.ok (r : Rule) : Bool :=
  r.come.all (·.length == r.start.length) && r.go.all (·.length == r.start.length) && decide (r.most < r.loads.length) &&
  decide (r.loads.countP (fun x => decide (r.low < x)) ≤ r.most) && decide (r.part = 0 ∨ r.loads.countP (fun x => decide (r.high < x)) ≤ r.most - 1) &&
  decide ((r.whole - r.part : Nat) * r.low + r.part * r.high ≤ r.limit)

theorem prefix_above {limit : Int} : ∀ (xs : List Int) (n : Nat) (y : Int), xs.Pairwise (fun a b => b ≤ a) → xs[n]? = some y → limit < y →
    n < xs.countP (fun x => decide (limit < x))
  | [], _, _, _, h, _ => by simp at h
  | x :: xs, 0, y, _, h, l => by
      simp at h
      subst h
      simp [l]
  | x :: xs, n+1, y, p, h, l => by
      rw [List.pairwise_cons] at p
      have h' : xs[n]? = some y := by simpa using h
      have up := p.1 y (List.mem_of_getElem? h')
      have more := prefix_above xs n y p.2 h' l
      have big : limit < x := by omega
      simp only [List.countP_cons, big, decide_true, ↓reduceIte]
      omega

/-- If at most `n` steps are above a level, so is not the load that is left once the `n` highest are left out. -/
theorem Rule.level (r : Rule) (level : Int) (n : Nat) (short : n < r.loads.length) (few : r.loads.countP (fun x => decide (level < x)) ≤ n) :
    r.sorted[n]?.getD 0 ≤ level := by
  have size : n < r.sorted.length := by
    unfold Rule.sorted
    rw [List.length_mergeSort]
    exact short
  rw [List.getElem?_eq_getElem size, Option.getD_some]
  refine Int.not_lt.mp fun above => ?_
  have down : r.sorted.Pairwise (fun a b => b ≤ a) := by
    have s := List.pairwise_mergeSort (le := fun a b : Int => decide (b ≤ a)) (by intro a b c; simp; omega) (by intro a b; simp; omega) r.loads
    exact s.imp (by intro a b h; simpa using h)
  have many := prefix_above r.sorted n _ down (List.getElem?_eq_getElem size) above
  have same := (List.mergeSort_perm r.loads (fun a b => decide (b ≤ a))).countP_eq (fun x => decide (level < x))
  unfold Rule.sorted at many
  omega

/-- If few enough steps are above the two levels, the percentile is within the limit. -/
theorem within (r : Rule) (ok : r.ok = true) : r.value ≤ r.limit := by
  simp only [Rule.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, short⟩, first⟩, second⟩, total⟩ := ok
  have a := Int.mul_le_mul_of_nonneg_left (r.level r.low r.most short first) (Int.natCast_nonneg (r.whole - r.part))
  have b : (r.part : Int) * r.sorted[r.most - 1]?.getD 0 ≤ r.part * r.high := by
    rcases second with none | second
    · simp [none]
    · exact Int.mul_le_mul_of_nonneg_left (r.level r.high (r.most - 1) (by omega) second) (Int.natCast_nonneg r.part)
  unfold Rule.value
  omega

theorem all_within (rs : List Rule) (ok : rs.all Rule.ok = true) : ∀ r ∈ rs, r.value ≤ r.limit :=
  fun r m => within r (List.all_eq_true.mp ok r m)

end Percentile
