/-! What has to leave a host before it meets its end limits, whatever comes in, and what that costs for several hosts together. -/
namespace Leaving

/-- The load of a host at one time step, and what each VM that can leave frees there. -/
structure Col where
  start : Int
  uses : List Int
deriving DecidableEq

/-- An end limit. The percentile lies `part`/`whole` of the way from the highest load once `most` are left out to the one above it.
`limit` is its limit times `whole`. A limit at every time step has `most` 0, `part` 0 and `whole` 1. -/
structure Rule where
  most : Nat
  part : Nat
  whole : Nat
  limit : Int
  cols : List Col

def freed : List Int → List Bool → Int
  | u :: us, b :: bs => (if b then u else 0) + freed us bs
  | _, _ => 0

/-- The load left at a time step when the VMs marked in `gone` have left. -/
def Col.load (c : Col) (gone : List Bool) : Int := c.start - freed c.uses gone

def sorted (xs : List Int) : List Int := xs.mergeSort (fun a b => decide (b ≤ a))

/-- The percentile times `whole`. -/
def Rule.value (r : Rule) (xs : List Int) : Int :=
  (r.whole - r.part : Nat) * (sorted xs)[r.most]?.getD 0 + r.part * (sorted xs)[r.most - 1]?.getD 0

/-- The final loads. `come` is what arrives at each time step, and can be any amount. -/
def Rule.final (r : Rule) (gone : List Bool) (come : Nat → Nat) : List Int :=
  r.cols.mapIdx fun j c => c.load gone + (come j : Int)

/-- A host with its rules, and what it costs to move each VM that can leave it. -/
structure Host where
  costs : List Nat
  rules : List Rule

def paid : List Nat → List Bool → Nat
  | k :: ks, b :: bs => (if b then k else 0) + paid ks bs
  | _, _ => 0

/-- The host meets all of its rules when these VMs leave and this comes to each rule and time step. -/
def Host.Met (h : Host) (gone : List Bool) (come : Nat → Nat → Nat) : Prop :=
  gone.length = h.costs.length ∧ ∀ (i : Nat) (r : Rule), h.rules[i]? = some r → r.value (r.final gone (come i)) ≤ r.limit

/-! The certificate: a tree that decides for one VM after another whether it leaves. A leaf names a rule that is broken even if every VM
that is left to decide and that the budget allows leaves too. -/

inductive Tree where
  | fail (rule price : Nat) (low high : Int)
  | split (stay leave : Tree)

/-- What VMs can free at most beyond `price` for each unit of their cost. With `price` times the budget added, no set within the budget frees more. -/
def reach (price : Nat) : List Nat → Nat → List Int → Int
  | k :: ks, b, u :: us => (if k ≤ b then max 0 (u - (price * k : Nat)) else 0) + reach price ks b us
  | _, _, _ => 0

/-- More than `most` of these loads are `low` or more, and at least `most` are `high` or more, and that is over the limit. -/
def Rule.Broken (r : Rule) (low high : Int) (xs : List Int) : Prop :=
  r.most < xs.countP (fun x => decide (low ≤ x)) ∧ (r.part = 0 ∨ r.most - 1 < xs.countP (fun x => decide (high ≤ x))) ∧
    r.limit < (r.whole - r.part : Nat) * low + r.part * high

instance (r : Rule) (low high : Int) (xs : List Int) : Decidable (r.Broken low high xs) := by
  unfold Rule.Broken
  infer_instance

def Col.next (leaves : Bool) (c : Col) : Col :=
  match c.uses with
  | [] => c
  | u :: us => ⟨if leaves then c.start - u else c.start, us⟩

def Rule.next (leaves : Bool) (r : Rule) : Rule := { r with cols := r.cols.map (Col.next leaves) }

def check : Tree → List Nat → Nat → List Rule → Bool
  | .fail i price low high, ks, b, rs =>
      match rs[i]? with
      | none => false
      | some r => decide (r.Broken low high (r.cols.map fun c => c.start - (reach price ks b c.uses + (price * b : Nat))))
  | .split s l, k :: ks, b, rs => check s ks b (rs.map (Rule.next false)) && (decide (b < k) || check l ks (b - k) (rs.map (Rule.next true)))
  | .split _ _, [], _, _ => false

/-- Every time step says what each VM frees. -/
def fine (n : Nat) (rs : List Rule) : Prop := ∀ r ∈ rs, ∀ c ∈ r.cols, c.uses.length = n

theorem reach_nonneg (price : Nat) : ∀ (ks : List Nat) (b : Nat) (us : List Int), 0 ≤ reach price ks b us
  | [], _, _ => by simp [reach]
  | _ :: _, _, [] => by simp [reach]
  | k :: ks, b, u :: us => by
      have := reach_nonneg price ks b us
      simp only [reach]
      split <;> omega

theorem freed_le (price : Nat) : ∀ (ks : List Nat) (b : Nat) (us : List Int) (gone : List Bool), us.length = ks.length →
    paid ks gone ≤ b → freed us gone ≤ reach price ks b us + (price * paid ks gone : Nat)
  | [], _, us, gone, n, _ => by
      have : us = [] := List.length_eq_zero_iff.mp (by simpa using n)
      subst this
      simp [freed, reach, paid]
  | k :: ks, b, [], _, n, _ => by simp at n
  | k :: ks, b, u :: us, [], n, _ => by
      have := reach_nonneg price (k :: ks) b (u :: us)
      simp only [freed, paid, Nat.mul_zero]
      omega
  | k :: ks, b, u :: us, g :: gone, n, cost => by
      simp only [paid] at cost
      have h := freed_le price ks b us gone (by simpa using n) (by omega)
      simp only [freed, reach, paid, Nat.mul_add]
      cases g
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
        split <;> omega
      · simp only [↓reduceIte] at cost ⊢
        split <;> omega

theorem countP_map_le (f g : Col → Int) (level : Int) : ∀ (cs : List Col), (∀ c ∈ cs, f c ≤ g c) →
    (cs.map f).countP (fun x => decide (level ≤ x)) ≤ (cs.map g).countP (fun x => decide (level ≤ x))
  | [], _ => by simp
  | c :: cs, h => by
      have ih := countP_map_le f g level cs (fun x m => h x (List.mem_cons_of_mem _ m))
      have hc := h c List.mem_cons_self
      simp only [List.map_cons, List.countP_cons, decide_eq_true_eq]
      split <;> split <;> omega

theorem Rule.Broken.mono {r : Rule} {low high : Int} {xs ys : List Int} (b : r.Broken low high xs)
    (h : ∀ level : Int, xs.countP (fun x => decide (level ≤ x)) ≤ ys.countP (fun x => decide (level ≤ x))) : r.Broken low high ys := by
  obtain ⟨one, two, over⟩ := b
  have h1 := h low
  have h2 := h high
  refine ⟨by omega, ?_, over⟩
  rcases two with two | two
  · exact Or.inl two
  · exact Or.inr (by omega)

theorem next_load (c : Col) (g : Bool) (gone : List Bool) (n : Nat) (len : c.uses.length = n + 1) : (c.next g).load gone = c.load (g :: gone) := by
  obtain ⟨s, us⟩ := c
  cases us with
  | nil => simp at len
  | cons u us =>
    cases g <;> simp [Col.next, Col.load, freed]
    omega

theorem fine_next {n : Nat} {rs : List Rule} (g : Bool) (f : fine (n + 1) rs) : fine n (rs.map (Rule.next g)) := by
  intro r hr c hc
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  have len := f r' hr' c' hc'
  obtain ⟨s, us⟩ := c'
  cases us with
  | nil => simp at len
  | cons u us => simpa [Col.next] using len

/-- A tree that passes shows that every set of VMs within the budget leaves some rule broken. -/
theorem sound : ∀ (t : Tree) (ks : List Nat) (b : Nat) (rs : List Rule), check t ks b rs = true → fine ks.length rs →
    ∀ gone : List Bool, gone.length = ks.length → paid ks gone ≤ b →
      ∃ (i : Nat) (r : Rule) (low high : Int), rs[i]? = some r ∧ r.Broken low high (r.cols.map (·.load gone))
  | .fail i price low high, ks, b, rs, ok, f, gone, _, cost => by
      unfold check at ok
      split at ok
      · simp at ok
      · next r e =>
        refine ⟨i, r, low, high, e, (of_decide_eq_true ok).mono fun level => countP_map_le _ _ level _ fun c m => ?_⟩
        have := freed_le price ks b c.uses gone (f r (List.mem_of_getElem? e) c m) cost
        have := Nat.mul_le_mul_left price cost
        unfold Col.load
        omega
  | .split _ _, [], _, _, ok, _, _, _, _ => by simp [check] at ok
  | .split s l, k :: ks, b, rs, ok, f, [], len, _ => by simp at len
  | .split s l, k :: ks, b, rs, ok, f, g :: gone, len, cost => by
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
      simp only [paid] at cost
      have step : ∃ (i : Nat) (r : Rule) (low high : Int), (rs.map (Rule.next g))[i]? = some r ∧ r.Broken low high (r.cols.map (·.load gone)) := by
        cases g
        · exact sound s ks b _ ok.1 (fine_next false f) gone (by simpa using len) (by simpa using cost)
        · simp only [↓reduceIte] at cost
          rcases ok.2 with no | yes
          · omega
          · exact sound l ks (b - k) _ yes (fine_next true f) gone (by simpa using len) (by omega)
      obtain ⟨i, r, low, high, e, broken⟩ := step
      rw [List.getElem?_map] at e
      cases e' : rs[i]? with
      | none => simp [e'] at e
      | some r' =>
        simp only [e', Option.map_some, Option.some.injEq] at e
        subst e
        refine ⟨i, r', low, high, e', ?_⟩
        have same : ((r'.next g).cols.map (·.load gone)) = r'.cols.map (·.load (g :: gone)) := by
          simp only [Rule.next, List.map_map]
          exact List.map_congr_left fun c m => next_load c g gone ks.length (f r' (List.mem_of_getElem? e') c m)
        rw [same] at broken
        exact broken

/-! From counts to the percentile. -/

theorem nth_ge {level : Int} : ∀ (xs : List Int) (n : Nat), xs.Pairwise (fun a b => b ≤ a) → n < xs.countP (fun x => decide (level ≤ x)) →
    level ≤ xs[n]?.getD 0
  | [], n, _, h => by simp at h
  | x :: xs, n, p, h => by
      rw [List.pairwise_cons] at p
      by_cases big : level ≤ x
      · cases n with
        | zero => simpa using big
        | succ n =>
          simp only [List.countP_cons, big, decide_true, ↓reduceIte] at h
          simpa using nth_ge xs n p.2 (by omega)
      · have none : xs.countP (fun x => decide (level ≤ x)) = 0 := by
          rw [List.countP_eq_zero]
          intro y m
          have := p.1 y m
          simp
          omega
        simp [big, none] at h

theorem sorted_ge {level : Int} (xs : List Int) (n : Nat) (h : n < xs.countP (fun x => decide (level ≤ x))) : level ≤ (sorted xs)[n]?.getD 0 := by
  have down : (sorted xs).Pairwise (fun a b => b ≤ a) := by
    have s := List.pairwise_mergeSort (le := fun a b : Int => decide (b ≤ a)) (by intro a b c; simp; omega) (by intro a b; simp; omega) xs
    exact s.imp (by intro a b h; simpa using h)
  refine nth_ge _ n down ?_
  have same := (List.mergeSort_perm xs (fun a b => decide (b ≤ a))).countP_eq (fun x => decide (level ≤ x))
  unfold sorted
  omega

theorem Rule.Broken.over {r : Rule} {low high : Int} {xs : List Int} (b : r.Broken low high xs) : r.limit < r.value xs := by
  obtain ⟨one, two, over⟩ := b
  have a := Int.mul_le_mul_of_nonneg_left (sorted_ge xs r.most one) (Int.natCast_nonneg (r.whole - r.part))
  have c : (r.part : Int) * high ≤ r.part * (sorted xs)[r.most - 1]?.getD 0 := by
    rcases two with none | two
    · simp [none]
    · exact Int.mul_le_mul_of_nonneg_left (sorted_ge xs (r.most - 1) two) (Int.natCast_nonneg r.part)
  unfold Rule.value
  omega

theorem countP_come (level : Int) (gone : List Bool) : ∀ (cs : List Col) (come : Nat → Nat),
    (cs.map (·.load gone)).countP (fun x => decide (level ≤ x)) ≤
      (cs.mapIdx fun j c => c.load gone + (come j : Int)).countP (fun x => decide (level ≤ x))
  | [], _ => by simp
  | c :: cs, come => by
      have ih := countP_come level gone cs (fun j => come (j + 1))
      simp only [List.map_cons, List.mapIdx_cons, List.countP_cons, decide_eq_true_eq]
      split <;> split <;> omega

/-! One host. -/

/-- A tree for a budget, and for each rule the time steps that it looks at, as the bits of a number. -/
structure Proof where
  budget : Nat
  steps : List Nat
  tree : Tree

def pick : List Col → Nat → List Col
  | [], _ => []
  | c :: cs, n => if n % 2 = 1 then c :: pick cs (n / 2) else pick cs (n / 2)

def cutTo : List Rule → List Nat → List Rule
  | r :: rs, n :: ns => { r with cols := pick r.cols n } :: cutTo rs ns
  | _, _ => []

def fineB (n : Nat) (rs : List Rule) : Bool := rs.all (·.cols.all fun c => c.uses.length == n)

/-- That host h costs at least `least` if it is met. A host that no budget helps can claim any number. -/
def Proof.ok (p : Proof) (h : Host) (least : Nat) : Bool :=
  decide (least = 0) || (decide (least ≤ p.budget + 1) || decide (h.costs.sum ≤ p.budget)) && fineB h.costs.length (cutTo h.rules p.steps) &&
    check p.tree h.costs p.budget (cutTo h.rules p.steps)

theorem pick_sublist : ∀ (cs : List Col) (n : Nat), (pick cs n).Sublist cs
  | [], _ => by simp [pick]
  | c :: cs, n => by
      unfold pick
      split
      · exact (pick_sublist cs _).cons_cons c
      · exact (pick_sublist cs _).cons c

theorem cutTo_get : ∀ (rs : List Rule) (ns : List Nat) (i : Nat) (r : Rule), (cutTo rs ns)[i]? = some r →
    ∃ r', rs[i]? = some r' ∧ r = { r' with cols := r.cols } ∧ r.cols.Sublist r'.cols
  | [], _, i, r, e => by simp [cutTo] at e
  | _ :: _, [], i, r, e => by simp [cutTo] at e
  | r0 :: rs, n :: ns, i, r, e => by
      cases i with
      | zero =>
        simp only [cutTo, List.getElem?_cons_zero, Option.some.injEq] at e
        subst e
        exact ⟨r0, by simp, rfl, pick_sublist _ _⟩
      | succ i =>
        simp only [cutTo, List.getElem?_cons_succ] at e ⊢
        exact cutTo_get rs ns i r e

theorem fineB_fine {n : Nat} {rs : List Rule} (ok : fineB n rs = true) : fine n rs := by
  intro r hr c hc
  simpa using List.all_eq_true.mp (List.all_eq_true.mp ok r hr) c hc

theorem paid_le : ∀ (ks : List Nat) (gone : List Bool), paid ks gone ≤ ks.sum
  | [], _ => by simp [paid]
  | _ :: _, [] => by simp [paid]
  | k :: ks, g :: gone => by
      have := paid_le ks gone
      simp only [paid, List.sum_cons]
      split <;> omega

/-- If the proof passes, meeting the host takes VMs that cost at least that much, whatever comes in. -/
theorem Proof.bound {p : Proof} {h : Host} {least : Nat} (ok : p.ok h least = true) {gone : List Bool} {come : Nat → Nat → Nat}
    (met : h.Met gone come) : least ≤ paid h.costs gone := by
  simp only [Proof.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with zero | ⟨⟨size, good⟩, tree⟩
  · omega
  by_cases cheap : paid h.costs gone ≤ p.budget
  · obtain ⟨i, r, low, high, e, broken⟩ := sound _ _ _ _ tree (fineB_fine good) gone met.1 cheap
    obtain ⟨r', e', same, sub⟩ := cutTo_get _ _ i r e
    have full : r'.Broken low high (r'.final gone (come i)) := by
      have b : r'.Broken low high (r.cols.map (·.load gone)) := by
        rw [same] at broken
        exact broken
      refine b.mono fun level => Nat.le_trans ((sub.map _).countP_le) ?_
      exact countP_come level gone r'.cols (come i)
    have := met.2 i r' e'
    have := full.over
    omega
  · have := paid_le h.costs gone
    omega

/-! Several hosts. No VM leaves two of them, so what it costs adds up. -/

/-- What happens to a host: which VMs leave, what comes in, and whether the plan counts it as met. -/
structure Outcome where
  gone : List Bool
  come : Nat → Nat → Nat
  met : Bool

def Holds : List Host → List Outcome → Prop
  | h :: hs, o :: os => (o.met = true → h.Met o.gone o.come) ∧ Holds hs os
  | [], [] => True
  | _, _ => False

def total : List Host → List Outcome → Nat
  | h :: hs, o :: os => paid h.costs o.gone + total hs os
  | _, _ => 0

def allOk : List Host → List Nat → List Proof → Bool
  | h :: hs, l :: ls, p :: ps => p.ok h l && allOk hs ls ps
  | [], [], [] => true
  | _, _, _ => false

/-- For any price: the hosts that are met cost at least that much each, less what the cheap ones are below it. -/
theorem adds_up (price : Nat) : ∀ (hs : List Host) (ls : List Nat) (ps : List Proof) (os : List Outcome), allOk hs ls ps = true → Holds hs os →
    os.countP (·.met) * price ≤ total hs os + (ls.map (price - ·)).sum
  | [], [], [], [], _, _ => by simp [total]
  | [], _, _, _ :: _, _, holds => by simp [Holds] at holds
  | _ :: _, _, _, [], _, holds => by simp [Holds] at holds
  | [], [], _ :: _, [], ok, _ => by simp [allOk] at ok
  | [], _ :: _, _, [], ok, _ => by simp [allOk] at ok
  | _ :: _, [], _, _ :: _, ok, _ => by simp [allOk] at ok
  | _ :: _, _ :: _, [], _ :: _, ok, _ => by simp [allOk] at ok
  | h :: hs, l :: ls, p :: ps, o :: os, ok, holds => by
      simp only [allOk, Bool.and_eq_true] at ok
      obtain ⟨here, rest⟩ := holds
      have ih := adds_up price hs ls ps os ok.2 rest
      simp only [List.countP_cons, total, List.map_cons, List.sum_cons]
      cases m : o.met
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · have := Proof.bound ok.1 (here m)
        simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
        omega

/-- If `count` hosts or more are met, the VMs that leave them cost at least `least`. -/
theorem cost_bound (price count least : Nat) (hs : List Host) (ls : List Nat) (ps : List Proof) (ok : allOk hs ls ps = true)
    (enough : least + (ls.map (price - ·)).sum ≤ count * price) (os : List Outcome) (holds : Holds hs os) (many : count ≤ os.countP (·.met)) :
    least ≤ total hs os := by
  have a := adds_up price hs ls ps os ok holds
  have b := Nat.mul_le_mul_right price many
  omega

/-- If the VMs that leave cost at most `most` together, at most `count` hosts are met. -/
theorem met_bound (price count most : Nat) (hs : List Host) (ls : List Nat) (ps : List Proof) (ok : allOk hs ls ps = true)
    (enough : most + 1 + (ls.map (price - ·)).sum ≤ (count + 1) * price) (os : List Outcome) (holds : Holds hs os) (few : total hs os ≤ most) :
    os.countP (·.met) ≤ count := by
  by_cases h : os.countP (·.met) ≤ count
  · exact h
  · have := cost_bound price (count + 1) (most + 1) hs ls ps ok enough os holds (by omega)
    omega

theorem total_le : ∀ (hs : List Host) (os : List Outcome), total hs os ≤ (hs.map (·.costs.sum)).sum
  | [], _ => by simp [total]
  | _ :: _, [] => by simp [total]
  | h :: hs, o :: os => by
      have := total_le hs os
      have := paid_le h.costs o.gone
      simp only [total, List.map_cons, List.sum_cons]
      omega

/-- At most `count` hosts are met, whatever leaves. -/
theorem met_ever (price count : Nat) (hs : List Host) (ls : List Nat) (ps : List Proof) (ok : allOk hs ls ps = true)
    (enough : (hs.map (·.costs.sum)).sum + 1 + (ls.map (price - ·)).sum ≤ (count + 1) * price) (os : List Outcome) (holds : Holds hs os) :
    os.countP (·.met) ≤ count :=
  met_bound price count _ hs ls ps ok enough os holds (total_le hs os)

/-- The same host, where every VM costs 1, so that the total is the number of moves. -/
def Host.count (h : Host) : Host := { h with costs := h.costs.map fun _ => 1 }

theorem Holds.count : ∀ {hs : List Host} {os : List Outcome}, Holds hs os → Holds (hs.map Host.count) os
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [Holds] at h
  | _ :: _, [], h => by simp [Holds] at h
  | h :: hs, o :: os, ⟨a, b⟩ => ⟨fun m => ⟨by simpa [Host.count] using (a m).1, (a m).2⟩, Holds.count b⟩

end Leaving
