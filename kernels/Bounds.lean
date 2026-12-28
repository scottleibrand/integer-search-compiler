import Std

namespace WordBounds

abbrev Span := Nat × Nat
def inside (x : Nat) (s : Span) := s.1 ≤ x ∧ x ≤ s.2

inductive Op where
  | add | sub | mul | div | rem | shl | shr | band | bor (bits : Nat) | xor (bits : Nat)
  | lt | le | gt | ge | eq | ne | low | high
  deriving Repr

def eval (x y : Nat) : Op → Nat
  | .add => x+y
  | .sub => x-y
  | .mul => x*y
  | .div => x/y
  | .rem => x%y
  | .shl => x <<< y
  | .shr => x >>> y
  | .band => x &&& y
  | .bor _ => x ||| y
  | .xor _ => x ^^^ y
  | .lt => if x < y then 1 else 0
  | .le => if x ≤ y then 1 else 0
  | .gt => if y < x then 1 else 0
  | .ge => if y ≤ x then 1 else 0
  | .eq => if x = y then 1 else 0
  | .ne => if x ≠ y then 1 else 0
  | .low => min x y
  | .high => max x y

def bounds (a b c d : Nat) : Op → Span
  | .add => (a+c,b+d)
  | .sub => (a-d,b-c)
  | .mul => (a*c,b*d)
  | .div => (a/d,b/c)
  | .rem => (0,min b (d-1))
  | .shl => (a <<< c,b <<< d)
  | .shr => (a >>> d,b >>> c)
  | .band => (0,min b d)
  | .bor k | .xor k => (0,2^k-1)
  | .lt => (if b < c then 1 else 0, if a < d then 1 else 0)
  | .le => (if b ≤ c then 1 else 0, if a ≤ d then 1 else 0)
  | .gt => (if d < a then 1 else 0, if c < b then 1 else 0)
  | .ge => (if d ≤ a then 1 else 0, if c ≤ b then 1 else 0)
  | .eq => (if a=b ∧ b=c ∧ c=d then 1 else 0, if a≤d ∧ c≤b then 1 else 0)
  | .ne => (if a≤d ∧ c≤b then 0 else 1, if a=b ∧ b=c ∧ c=d then 0 else 1)
  | .low => (min a c,min b d)
  | .high => (max a c,max b d)

def guard (a b c d : Nat) (ordered : Bool) : Op → Bool
  | .sub => ordered || decide (d ≤ a)
  | .div | .rem => decide (0 < c)
  | .shl | .shr => decide (d < 32)
  | .bor k | .xor k => decide (b < 2^k ∧ d < 2^k)
  | _ => true

def safe (x y : Nat) : Op → Prop
  | .sub => y ≤ x
  | .div | .rem => 0 < y
  | .shl | .shr => y < 32
  | _ => True

theorem enclosed (op : Op) (a b c d x y : Nat) (ordered : Bool)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (ord : ordered = true → y ≤ x) (h : guard a b c d ordered op = true) :
    safe x y op ∧ inside (eval x y op) (bounds a b c d op) := by
  cases op <;> simp only [eval, bounds, guard, safe, inside, Bool.or_eq_true,
    decide_eq_true_eq, true_and] at *
  all_goals try omega
  case mul => exact ⟨Nat.mul_le_mul hx.1 hy.1,Nat.mul_le_mul hx.2 hy.2⟩
  case div =>
    exact ⟨by omega,Nat.div_le_div hx.1 hy.2 (by omega),Nat.div_le_div hx.2 hy.1 (by omega)⟩
  case rem =>
    have := Nat.mod_lt x (by omega : y>0)
    have := Nat.mod_le x y
    omega
  case shl =>
    simp only [Nat.shiftLeft_eq]
    exact ⟨by omega,Nat.mul_le_mul hx.1 (Nat.pow_le_pow_right (by decide) hy.1),
      Nat.mul_le_mul hx.2 (Nat.pow_le_pow_right (by decide) hy.2)⟩
  case shr =>
    simp only [Nat.shiftRight_eq_div_pow]
    exact ⟨by omega,Nat.div_le_div hx.1 (Nat.pow_le_pow_right (by decide) hy.2) (by simp),
      Nat.div_le_div hx.2 (Nat.pow_le_pow_right (by decide) hy.1) (by simp)⟩
  case band =>
    have l := Nat.and_le_left (n:=x) (m:=y)
    have r := Nat.and_le_right (n:=x) (m:=y)
    omega
  case bor k =>
    have := Nat.or_lt_two_pow (Nat.lt_of_le_of_lt hx.2 h.1) (Nat.lt_of_le_of_lt hy.2 h.2)
    omega
  case xor k =>
    have := Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt hx.2 h.1) (Nat.lt_of_le_of_lt hy.2 h.2)
    omega
  all_goals grind

def check (op : Op) (a b c d : Nat) (ordered : Bool) (out : Span) :=
  guard a b c d ordered op && bounds a b c d op == out && decide (out.2 < 2^32)

theorem certified (op : Op) (a b c d : Nat) (ordered : Bool) (out : Span)
    (h : check op a b c d ordered out = true)
    (x y : Nat) (hx : inside x (a,b)) (hy : inside y (c,d))
    (ord : ordered = true → y ≤ x) :
    safe x y op ∧ inside (eval x y op) out ∧ eval x y op < 2^32 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hh := enclosed op a b c d x y ordered hx hy ord h.1.1
  rw [h.1.2] at hh
  exact ⟨hh.1,hh.2,Nat.lt_of_le_of_lt hh.2.2 h.2⟩

/-- Half-open dependency intervals are contained in guarded memory.
    A predecessor can refer only to a live row, strictly before its writer. -/
def reads (words t depth : Nat) (groups : List Span) (r : Bool × Span) : Bool :=
  let lo := r.2.1
  let hi := r.2.2
  if r.1 then decide (hi ≤ t ∧ t < lo + depth)
  else decide (hi ≤ words) && groups.any fun g => decide (g.1 ≤ lo ∧ hi ≤ g.2)

theorem live (words t depth : Nat) (groups : List Span) (r : Bool × Span)
    (h : reads words t depth groups r = true) (i : Nat) (lo : r.2.1 ≤ i) (hi : i < r.2.2) :
    if r.1 then i < t ∧ t-i < depth else i < words ∧ ∃ g ∈ groups, g.1 ≤ i ∧ i < g.2 := by
  cases flag : r.1 <;> simp [reads,flag] at *
  · obtain ⟨_,g,mem,_,_⟩ := h
    exact ⟨by omega,g,mem,by omega,by omega⟩
  · omega

#print axioms certified
#print axioms live
end WordBounds

namespace WordBounds

/-- The segmented CPU emitter converts a unit-stride address with a cap
    into either a contiguous load up to the cap, or a broadcast after it. -/
theorem segment (limit start offset : Nat)
    (insideRun : start < limit → offset ≤ limit-start) :
    min limit (start+offset) =
      min limit start + (if min limit start < limit then offset else 0) := by
  split <;> omega

theorem guardSegment (first stop bound c : Nat) (hc : first ≤ c ∧ c < stop)
    (cut : first < bound → stop ≤ bound) : c < bound ↔ first < bound := by omega

/-- Branch information for a checked subtraction. -/
theorem ordered (x y : Nat) (h : eval x y .lt = 0) : y ≤ x := by
  simp [eval] at h
  omega

#print axioms segment
#print axioms guardSegment
#print axioms ordered
end WordBounds
