
namespace WrapProof
open PastaLean.User.Root SliceProof

def walk (steps : List Int) (width : Int) (word : String) (accum : List String) :=
  Id.run do
    let mut result := accum
    let mut rest := word
    for _ in steps do
      result := pyAppend result (pySlice rest none (some width) none)
      rest := pySlice rest (some width) none none
    return result

def readAt (word : String) (width i : Int) :=
  pySlice word (some i) (some (i + width)) none

theorem series (word : String) (w : Nat) (n i : Nat) (accum : List String) :
    let steps := (List.range' i n w).map (fun (j : Nat) => (j:Int))
    walk steps (↑w) (String.ofList (word.toList.drop i)) accum =
      accum ++ steps.map (readAt word (↑w)) := by
  induction n generalizing i accum with
  | zero => simp [walk]
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, Int.zero_add]
    let rest := String.ofList (word.toList.drop i)
    have front_eq : pySlice rest none (some (↑w)) none = readAt word (↑w) (↑i) := by
      change String.ofList (pyListSliceStep rest.toList none (some ↑w) none) =
        String.ofList (pyListSliceStep word.toList (some ↑i) (some (↑i + ↑w)) none)
      rw [front, middle]
      simp [rest]
    have back_eq : pySlice rest (some (↑w)) none none =
        String.ofList (word.toList.drop (i+w)) := by
      change String.ofList (pyListSliceStep rest.toList (some ↑w) none none) = _
      rw [back]
      simp [rest, List.drop_drop]
    let more := (List.range' (i+w) n w).map (fun (j : Nat) => (j:Int))
    unfold walk
    simp only [List.forIn_cons]
    change walk more ↑w (pySlice rest (some ↑w) none none)
        (pyAppend accum (pySlice rest none (some ↑w) none)) = _
    rw [front_eq, back_eq]
    have h := ih (i+w) (accum ++ [readAt word ↑w ↑i])
    simp only [Int.zero_add, List.append_assoc, List.singleton_append] at h
    exact h

theorem indexed_ok (word : String) (width : Int) (pos : width > 0) :
    indexed word width = copying word width := by
  let steps := pyRange (pyLen word) 0 width
  change steps.map (readAt word width) = walk steps width word []
  let n := ((pyLen word - (0:Int) + width - 1) / width).toNat
  have e : steps = (List.range' 0 n width.toNat).map (fun (j : Nat) => (j:Int)) := by
    simp [steps, pyRange, pos, n]
    exact List.map_eq_flatMap.symm
  rw [e]
  have h := series word width.toNat n 0 []
  simp only [Int.toNat_of_nonneg pos.le, List.drop_zero, String.ofList_toList, List.nil_append] at h
  exact h.symm

theorem verified : chunks = copying := by
  compose_route chunks using [indexed_ok]
end WrapProof
#print axioms WrapProof.verified
