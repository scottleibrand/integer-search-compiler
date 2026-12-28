import Std

/- Algebra used by the connected pair histogram. F is the weight of a
tuple of selected pairs, evaluated at the integer packing base. Subscripts
are the rows included in the tuple. K is its connected correction. -/
namespace PairHistogram

def k2 (a b ab : Int) := ab - a*b
def k3 (a b c ab ac bc abc : Int) :=
  abc - (a*bc + k2 a b ab*c + k2 a c ac*b)
def k4 (a b c d ab ac ad bc bd cd abc abd acd bcd abcd : Int) :=
  abcd - (a*bcd + k2 a b ab*cd + k2 a c ac*bd + k2 a d ad*bc +
    k3 a b c ab ac bc abc*d + k3 a b d ab ad bd abd*c + k3 a c d ac ad cd acd*b)

variable (a b c d ab ac ad bc bd cd abc abd acd bcd abcd : Int)

theorem split2 : k2 a b (a*b) = 0 := by simp [k2]
theorem split3 : k3 a b c (a*b) (a*c) bc (a*bc) = 0 := by simp [k3,split2]
theorem split4one :
    k4 a b c d (a*b) (a*c) (a*d) bc bd cd (a*bc) (a*bd) (a*cd) bcd (a*bcd) = 0 := by
  simp [k4,split2,split3]

theorem split4two :
    k4 a b c d ab (a*c) (a*d) (b*c) (b*d) cd (ab*c) (ab*d) (a*cd) (b*cd) (ab*cd) = 0 := by
  simp only [k4,k3,k2]
  grind

/-- Adjacent exchanges suffice to move either component of a split first. -/
theorem perm3 :
    k3 a b c ab ac bc abc = k3 b a c ab bc ac abc ∧
    k3 a b c ab ac bc abc = k3 a c b ac ab bc abc := by
  simp only [k3,k2]
  constructor <;> grind

theorem perm4 :
    k4 a b c d ab ac ad bc bd cd abc abd acd bcd abcd =
    k4 b a c d ab bc bd ac ad cd abc abd bcd acd abcd ∧
    k4 a b c d ab ac ad bc bd cd abc abd acd bcd abcd =
    k4 a c b d ac ab ad bc cd bd abc acd abd bcd abcd ∧
    k4 a b c d ab ac ad bc bd cd abc abd acd bcd abcd =
    k4 a b d c ab ad ac bd bc cd abd abc acd bcd abcd := by
  simp only [k4,k3,k2]
  refine ⟨?_,?_,?_⟩ <;> grind

/-- For each root component the rows on the two sides are disjoint.
    Their choices form a Cartesian product, even if their labels overlap. -/
theorem separate (xs ys : List Int) :
    (xs.map fun x => (ys.map fun y => x*y).sum).sum = xs.sum * ys.sum := by
  have mul (x : Int) : (ys.map fun y => x*y).sum = x*ys.sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih, Int.mul_add]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons,ih,mul,Int.add_mul]

def diff (i : Nat) (f : Nat → Int) (u : Nat) := f u - f (u ||| i)

theorem correction (i j u : Nat) (f : Nat → Int) :
    f (u ||| (i ||| j)) = f (u ||| i) + f (u ||| j) - f u + diff i (diff j f) u := by
  simp only [diff,Nat.or_assoc]
  omega

theorem idem (i u : Nat) (f : Nat → Int) :
    diff i (diff i f) u = diff i f u := by
  simp [diff,Nat.or_assoc]

theorem commute (i j u : Nat) (f : Nat → Int) :
    diff i (diff j f) u = diff j (diff i f) u := by
  simp only [diff,Nat.or_assoc,Nat.or_comm j i]
  omega

theorem discard (i u : Nat) (f : Nat → Int) (h : u ||| i = u) :
    diff i f u = 0 := by simp [diff,h]

theorem unpack (lo hi B : Nat) (small : lo < B) :
    (lo+hi*B)%B = lo ∧ (lo+hi*B)/B = hi := by
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ (by omega : B>0),
    Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.zero_add]
  exact ⟨rfl,rfl⟩

#print axioms split2
#print axioms split3
#print axioms split4one
#print axioms split4two
#print axioms perm3
#print axioms perm4
#print axioms separate
#print axioms correction
#print axioms idem
#print axioms commute
#print axioms discard
#print axioms unpack
end PairHistogram
