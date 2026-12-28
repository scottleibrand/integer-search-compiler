import finite.Word

/- Fixed SysV AMD64 leaf routine. Byte-addressed, read-only 64-bit word
loads. Model the live flags only. "ret" is the observation boundary.
The opcode/ABI model and valid mapping of host memory are assumptions. -/
namespace Carry
open WordCount

inductive Op where
  | zeroA | zeroD | testN | jumpZero | loadC | compareCA | addCarry
  | copyC | advance | decN | jumpMore | ret
open Op

def bytes : Op → List Nat
  | zeroA => [0x31,0xc0]
  | zeroD => [0x31,0xd2]
  | testN => [0x48,0x85,0xf6]
  | jumpZero => [0x74,0x16]
  | loadC => [0x48,0x8b,0x0f]
  | compareCA => [0x48,0x39,0xc1]
  | addCarry => [0x48,0x83,0xd2,0x00]
  | copyC => [0x48,0x89,0xc8]
  | advance => [0x48,0x83,0xc7,0x08]
  | decN => [0x48,0xff,0xce]
  | jumpMore => [0x75,0xea]
  | ret => [0xc3]

def entry := [zeroA,zeroD,testN,jumpZero]
def body := [loadC,compareCA,addCarry,copyC,advance,decN,jumpMore]
def code := (entry ++ body ++ [ret]).flatMap bytes
-- The runner reads this literal and compares the loaded symbol byte for byte.
def expected := [49,192,49,210,72,133,246,116,22,72,139,15,72,57,193,72,131,210,0,72,137,200,72,131,199,8,72,255,206,117,234,195]
theorem layout : code = expected ∧ (entry.flatMap bytes).length = 9 ∧
    (body.flatMap bytes).length = 22 ∧ 9 + 0x16 = 31 ∧ 31 + 0xea = 256 + 9 := by decide +kernel

structure Reg where
  a : UInt64
  d : UInt64
  c : UInt64
  di : UInt64
  si : UInt64
  preserved : List UInt64
  cf : Bool
  zf : Bool
  taken : Bool

abbrev Memory := Nat → Option UInt64

def tick (mem : Memory) (s : Reg) : Op → Option Reg
  | zeroA => some {s with a := 0}
  | zeroD => some {s with d := 0}
  | testN => some {s with zf := s.si == 0}
  | jumpZero => some {s with taken := s.zf}
  | loadC => (mem s.di.toNat).map fun w => {s with c := w}
  | compareCA => some {s with cf := decide (s.c < s.a)}
  | addCarry => some {s with d := s.d + (if s.cf then 1 else 0)}
  | copyC => some {s with a := s.c}
  | advance => some {s with di := s.di + 8}
  | decN => some {s with si := s.si - 1, zf := s.si - 1 == 0}
  | jumpMore => some {s with taken := !s.zf}
  | ret => some s

-- Each taken jump targets the start of body. Fallthrough reaches ret.
def loop (mem : Memory) : Nat → Reg → Option Reg
  | 0, _ => none
  | fuel+1, s => do
    let t ← body.foldlM (tick mem) s
    if t.taken then loop mem fuel t else tick mem t ret

def run (mem : Memory) (fuel : Nat) (s : Reg) : Option Reg := do
  let t ← entry.foldlM (tick mem) s
  if t.taken then tick mem t ret else loop mem fuel t

-- ds are the true successive increments. The machine sees only low residues.
def reads (mem : Memory) (ptr : Nat) (start : UInt64) : List Nat → Prop
  | [] => True
  | d::ds => mem ptr = some (start + low d) ∧ reads mem (ptr+8) (start + low d) ds

def value (s : Reg) : Nat := s.d.toNat*B + s.a.toNat

def result (s : Reg) (ds : List Nat) (out : Option Reg) : Prop :=
  ∃ t, out = some t ∧ t.preserved = s.preserved ∧ t.si = 0 ∧
    t.di.toNat = s.di.toNat + 8*ds.length ∧ value t = value s + ds.sum

def after (s : Reg) (v : UInt64) : Reg :=
  {s with a := v, c := v, di := s.di+8, si := s.si-1, d := s.d + (if v < s.a then 1 else 0), cf := decide (v < s.a), zf := s.si-1 == 0, taken := !(s.si-1 == 0)}

theorem block (mem : Memory) (s : Reg) (v : UInt64) (load : mem s.di.toNat = some v) :
    body.foldlM (tick mem) s = some (after s v) := by
  simp [body, List.foldlM, tick, load, after]

theorem advance_ok (s : Reg) (x : Nat) (small : x < B) (room : s.d.toNat+1 < B) :
    value (after s (s.a + low x)) = value s + x := by
  have h := WordCount.carry s.a (s.a + low x)
  rw [UInt64.add_comm s.a (low x), UInt64.add_sub_cancel, UInt64.add_comm (low x) s.a,
      recover x small] at h
  unfold value after
  dsimp
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at h <;>
    rw [UInt64.toNat_add] <;> simp only [UInt64.toNat_one, UInt64.toNat_zero] <;> unfold B at * <;> omega

theorem loop_ok (mem : Memory) (s : Reg) (xs : List Nat)
    (ne : xs ≠ []) (cnt : s.si.toNat = xs.length)
    (space : s.di.toNat + 8*xs.length < B)
    (room : s.d.toNat + xs.length < B)
    (data : reads mem s.di.toNat s.a xs) (small : ∀ x ∈ xs, x < B) :
    result s xs (loop mem xs.length s) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    let t := after s (s.a + low x)
    rw [List.length_cons] at cnt space room
    obtain ⟨load, data⟩ := data
    have v : value t = value s + x :=
      advance_ok _ _ (small _ (by simp)) (by omega)
    have addr : t.di.toNat = s.di.toNat+8 := by
      change (s.di + 8).toNat = _
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt] <;> simp <;> unfold B at space <;> omega
    have size : t.si.toNat = xs.length := by
      change (s.si - 1).toNat = _
      rw [UInt64.toNat_sub]
      simp
      have sz := s.si.toNat_lt
      have : 2^64 + s.si.toNat - 1 = xs.length + 2^64 := by omega
      omega
    have high : t.d.toNat ≤ s.d.toNat + 1 := by
      unfold t after
      simp only [UInt64.toNat_add]
      apply Nat.le_trans (Nat.mod_le _ _); split <;> simp
    rw [List.length_cons, loop, block _ _ _ load]
    change result _ _ (if t.taken then loop mem xs.length t else some t)
    have cond : t.taken = true ↔ t.si ≠ 0 := by simp [t,after]
    split
    · rename_i h
      have hs : t.si ≠ 0 := cond.mp h
      have hn : xs ≠ [] := by
        intro e
        apply hs
        apply UInt64.toNat_inj.mp
        rw [size,e]; rfl
      obtain ⟨u, e, p, c, a, w⟩ := ih t hn size (by omega) (by omega)
        (by rw [addr]; exact data) (fun y hy => small y (by simp [hy]))
      exact ⟨u,e,p,c,by rw [List.length_cons]; omega,by rw [List.sum_cons]; omega⟩
    · rename_i h
      have z : t.si = 0 := by simpa [cond] using h
      have hz : xs = [] := by simpa [z] using size.symm
      subst xs
      exact ⟨t,rfl,rfl,z,by simpa using addr,by simpa using v⟩

theorem machine (mem : Memory) (s : Reg) (xs : List Nat)
    (cnt : s.si.toNat = xs.length)
    (space : s.di.toNat + 8*xs.length < B)
    (data : reads mem s.di.toNat 0 xs)
    (small : ∀ x ∈ xs, x < B) :
    ∃ t, run mem xs.length s = some t ∧ t.preserved = s.preserved ∧ t.si = 0 ∧
      t.di.toNat = s.di.toNat + 8*xs.length ∧ value t = xs.sum := by
  have e : entry.foldlM (tick mem) s =
      some {s with a:=0, d:=0, zf:=s.si == 0, taken:=s.si == 0} := by
    simp [entry, List.foldlM, tick]
  unfold run
  rw [e]
  cases xs with
  | nil =>
    have z : s.si = 0 := UInt64.toNat_inj.mp cnt
    simp [z,tick,value]
  | cons x xs =>
    have nz : s.si ≠ 0 := by intro bad; simp [bad] at cnt
    let t := {s with a:=0, d:=0, zf:=s.si == 0, taken:=s.si == 0}
    have start : value t = 0 := by simp [t,value]
    have room : t.d.toNat + (x::xs).length < B := by
      change (0 : UInt64).toNat + _ < _
      rw [UInt64.toNat_zero]; omega
    obtain ⟨u, ok, same, zero, addr, ans⟩ :=
      loop_ok mem t (x::xs) (by simp) cnt space room data small
    refine ⟨u, ?_, same, zero, addr, by simpa [start] using ans⟩
    simpa [t,nz] using ok

#print axioms machine
#print axioms layout
end Carry
