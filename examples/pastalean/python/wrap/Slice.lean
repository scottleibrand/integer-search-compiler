
namespace SliceProof

theorem go (xs : List Char) (hi : Nat) (cap : hi ≤ xs.length)
    (fuel i : Nat) (acc : List Char) (enough : hi ≤ i+fuel) :
    pyListSliceStep.go (↑xs.length) 1 xs.toArray hi i fuel acc =
      acc.reverse ++ (xs.drop i).take (hi-i) := by
  induction fuel generalizing i acc with
  | zero =>
    simp [pyListSliceStep.go, Nat.sub_eq_zero_of_le (show hi ≤ i by omega)]
  | succ fuel ih =>
    by_cases h : i < hi
    · have l : i < xs.length := by omega
      rw [pyListSliceStep.go]
      simp only [show (1:Int) > 0 by decide, ↓reduceIte]
      simp [h, l]
      rw [← Int.natCast_succ, ih (i+1) _ (by omega), List.drop_eq_getElem_cons l]
      rw [show hi-i = (hi-(i+1))+1 by omega]
      simp only [List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [pyListSliceStep.go, h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

theorem middle (xs : List Char) (i w : Nat) :
    pyListSliceStep xs (some ↑i) (some (↑i + ↑w)) none =
    (xs.drop i).take w := by
  let a := min i xs.length
  let b := min (i+w) xs.length
  have ab : b ≤ xs.length := by unfold b; omega
  have ha : (if (i:Int) < 0 then max 0 ((xs.length:Int)+i) else min (i:Int) xs.length) = ↑a := by unfold a; omega
  have hb : (if (i:Int)+w < 0 then max 0 ((xs.length:Int)+(i+w)) else min ((i:Int)+w) xs.length) = ↑b := by unfold b; omega
  change pyListSliceStep.go (↑xs.length) 1 xs.toArray _ _ (xs.length+1) [] = _
  simp only [Option.getD, show (1:Int)>0 by decide, ↓reduceIte]
  rw [hb, ha, go xs b ab _ _ _ (by omega)]
  simp only [List.reverse_nil, List.nil_append]
  unfold a b
  by_cases hi : i ≤ xs.length
  · rw [Nat.min_eq_left hi]
    by_cases hw : i+w ≤ xs.length
    · rw [Nat.min_eq_left hw, Nat.add_sub_cancel_left]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp;omega)]
  · simp [Nat.min_eq_right (show xs.length ≤ i by omega), List.drop_eq_nil_of_le (show xs.length ≤ i by omega)]

theorem front (xs : List Char) (w : Nat) :
    pyListSliceStep xs none (some ↑w) none = xs.take w := by
  have h := middle xs 0 w
  simp only [Int.natCast_zero, Int.zero_add, List.drop_zero] at h
  change pyListSliceStep.go (↑xs.length) 1 xs.toArray _ 0 (xs.length+1) [] = _
  change pyListSliceStep.go (↑xs.length) 1 xs.toArray _ _ (xs.length+1) [] = _ at h
  simpa [Int.min_def] using h

theorem back (xs : List Char) (w : Nat) :
    pyListSliceStep xs (some ↑w) none none = xs.drop w := by
  change pyListSliceStep.go (↑xs.length) 1 xs.toArray (↑xs.length) _ (xs.length+1) [] = _
  have h : (if (w:Int)<0 then max 0 ((xs.length:Int)+w) else min (w:Int) xs.length) = ↑(min w xs.length) := by omega
  simp only [Option.getD, show (1:Int)>0 by decide, ↓reduceIte]
  rw [h, go xs xs.length (Nat.le_refl _) _ _ _ (by omega)]
  by_cases hw : w ≤ xs.length
  · simp [Nat.min_eq_left hw, List.take_of_length_le]
  · simp [Nat.min_eq_right (show xs.length ≤ w by omega), List.drop_eq_nil_of_le (show xs.length ≤ w by omega)]
end SliceProof
