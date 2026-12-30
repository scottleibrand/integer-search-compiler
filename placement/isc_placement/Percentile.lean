/-! End limits that may be exceeded at some time steps. A percentile is such a limit. -/
namespace Percentile

/-- Loads of a host at the time steps that count, those of the VMs that come and go, the limit, and how many steps may be above it. -/
structure Rule where
  start : List Int
  come : List (List Int)
  go : List (List Int)
  limit : Int
  most : Nat

def Rule.loads (r : Rule) : List Int :=
  r.go.foldl (List.zipWith (· - ·)) (r.come.foldl (List.zipWith (· + ·)) r.start)

/-- The loads from the highest to the lowest. -/
def Rule.sorted (r : Rule) : List Int := r.loads.mergeSort (fun a b => decide (b ≤ a))

/-- The highest load once the `most` highest are left out: the percentile by nearest rank. Without any left, the limit itself. -/
def Rule.value (r : Rule) : Int := r.sorted[r.most]?.getD r.limit

/-- What the kernel counts. -/
def Rule.ok (r : Rule) : Bool :=
  r.come.all (·.length == r.start.length) && r.go.all (·.length == r.start.length) && r.loads.countP (fun x => decide (r.limit < x)) ≤ r.most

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

/-- If few enough steps are above the limit, the percentile is within it. -/
theorem within (r : Rule) (ok : r.ok = true) : r.value ≤ r.limit := by
  simp only [Rule.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  unfold Rule.value
  cases e : r.sorted[r.most]? with
  | none => simp
  | some y =>
    simp only [Option.getD_some]
    refine Int.not_lt.mp fun above => ?_
    have down : r.sorted.Pairwise (fun a b => b ≤ a) := by
      have s := List.pairwise_mergeSort (le := fun a b : Int => decide (b ≤ a)) (by intro a b c; simp; omega) (by intro a b; simp; omega) r.loads
      exact s.imp (by intro a b h; simpa using h)
    have many := prefix_above r.sorted r.most y down e above
    have same := (List.mergeSort_perm r.loads (fun a b => decide (b ≤ a))).countP_eq (fun x => decide (r.limit < x))
    unfold Rule.sorted at many
    omega

theorem all_within (rs : List Rule) (ok : rs.all Rule.ok = true) : ∀ r ∈ rs, r.value ≤ r.limit :=
  fun r m => within r (List.all_eq_true.mp ok r m)

end Percentile
