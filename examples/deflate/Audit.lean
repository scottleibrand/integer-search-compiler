import Trial
import Zip.Spec.DeflateBlockSplit
import Zip.Spec.DeflateRoundtripProduction

namespace Zip.Native.Deflate.Grid

/-- A slow, direct specification using the original unpacked tokens. -/
def direct (t : Array LZ77Token) (s : Nat) : Segment.Cost :=
  fun i j => bits (tokenFreqs (t.extract (i*s) (j*s)))

theorem prices_eq (d : ByteArray) (s i j : Nat) (h : i < j)
    (hj : j ≤ count (lz77OptimalIter d) s) :
    prices (lz77OptimalIter d) s i j = direct (lz77OptimalIter d) s i j := by
  have hu : ((lz77OptimalIter d).map packTok).map unpackTok = lz77OptimalIter d := by
    apply Array.ext
    · simp
    intro k ha hb
    simp only [Array.getElem_map]
    exact unpackTok_packTok _ (lz77OptimalIter_encodable d _ (by
      simp))
  unfold prices direct
  rw [Segment.total_eq _ _ _ _ _ tokenFreqsP_append _ _ (by omega),
    show i + (j-i) = j by omega, tokenFreqsP_eq, Array.map_extract, hu]

theorem path_eq {c c' : Segment.Cost} {w n : Nat} {p : Segment.Plan}
    (hp : Segment.Path c w n p) (he : ∀ i j, i < j → j ≤ n → c i j = c' i j) :
    Segment.Path c' w n p := by
  induction hp with
  | start => exact .start
  | @edge i j q _ lt le ih =>
    have eq : Segment.extend c i j q = Segment.extend c' i j q := by
      simp [Segment.extend, he i j lt (by omega)]
    rw [eq]
    exact .edge (ih fun a b ab bi => he a b ab (by omega)) lt le

theorem grid_optimal (d : ByteArray) (s w : Nat) (hw : 0 < w) :
    let t := lz77OptimalIter d
    Segment.Opt (direct t s) w (count t s) (plan t s w) := by
  let t := lz77OptimalIter d
  have ho := Segment.optimal (prices t s) w (count t s) hw
  exact ⟨path_eq ho.1 (prices_eq d s), fun q hq =>
    ho.2 q (path_eq hq fun i j h hj => (prices_eq d s i j h hj).symm)⟩

/-- Arbitrary cuts on the level-10 parse. The decoder proof is independent
    of the price model and the optimization theorem. -/
theorem emitted (d : ByteArray) (cs : List Nat) (hn : d.size ≠ 0) :
    Deflate.Spec.decode (Deflate.Spec.bytesToBits (encode d (lz77OptimalIter d) cs)) =
      some d.data.toList := by
  let t := lz77OptimalIter d
  have res := lz77OptimalIter_resolves d
  unfold tokensToSymbols at res
  rw [Deflate.Spec.resolveLZ77_eobFree_eob _ []
    (mem_map_toLZ77Symbol_ne_endOfBlock t.toList)] at res
  have pos : 0 < t.size := by
    apply Nat.pos_of_ne_zero
    intro h
    have ht : t.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h)
    change Deflate.Spec.resolveLZ77 (t.toList.map LZ77Token.toLZ77Symbol) [] =
      some d.data.toList at res
    rw [ht, List.map_nil, Deflate.Spec.resolveLZ77_nil, Option.some.injEq] at res
    have := congrArg List.length res
    simp at this
    omega
  obtain ⟨b, e, wf, dec⟩ := emitSharedBlocksAt_decode d t hn (lz77OptimalIter_encodable d)
    t.size 0 cs [] d.data.toList BitWriter.empty (by omega) pos BitWriter.empty_wf
    (by rw [List.drop_zero]; exact res)
  rw [BitWriter.empty_toBits, List.nil_append] at e
  unfold encode deflateDynamicBlocksSharedAtTokens
  rw [ite_eq_right (by simpa using hn), flush_toBits_aligned _ wf, e]
  exact dec _

theorem roundtrip (d : ByteArray) (s w m : Nat) (hm : d.size ≤ m) :
    Zip.Native.Inflate.inflate (guarded d s w) m = .ok d := by
  have base := inflate_deflateRaw d 10 m hm
  unfold guarded
  split
  · exact base
  · rename_i h
    have hdec := emitted d (cuts (plan (lz77OptimalIter d) s w) s) (by omega)
    have href := inflate_complete (candidate d s w) d.data.toList m
      (by simpa using hm) hdec
    rw [show ByteArray.mk ⟨d.data.toList⟩ = d by simp] at href
    have ha := (Zip.Native.Inflate.inflate_ok_iff_reference _ _ _).mpr href
    refine Eq.trans (Bridge.keep_sound (fun _ : Unit => deflateRaw d 10)
      (fun _ => candidate d s w) (fun x => Zip.Native.Inflate.inflate x m)
      (fun _ _ => ha.trans base.symm) ()) base

theorem no_regression (d : ByteArray) (s w : Nat) :
    (guarded d s w).size ≤ (deflateRaw d 10).size := by
  unfold guarded
  split
  · exact Nat.le_refl _
  · rw [Bridge.keep_size]; exact Nat.min_le_left _ _

theorem prefix_bits {t : Array LZ77Token} {s w j : Nat} {p : Segment.Plan}
    (hs : 0 < s) (hp : Segment.Path (direct t s) w j p) (hj : j*s < t.size)
    (rest : List Nat) :
    sharedPartitionBits t (cuts p s ++ rest) 0 =
      p.bits + sharedPartitionBits t rest (j*s) := by
  induction hp generalizing rest with
  | start => simp [cuts, Segment.empty]
  | @edge i j p _ lt le ih =>
    have h := Nat.mul_lt_mul_of_pos_right lt hs
    rw [show cuts (Segment.extend (direct t s) i j p) s ++ rest =
        cuts p s ++ j*s :: rest by simp [cuts, Segment.extend], ih (by omega)]
    rw [sharedPartitionBits]
    simp only [List.headD_cons, Nat.max_eq_left (show i*s+1 ≤ j*s by omega),
      Nat.min_eq_left (Nat.le_of_lt hj), ge_iff_le, ite_eq_right (by omega : ¬ t.size ≤ j*s),
      List.tail_cons, Segment.extend, direct, bits, Nat.add_assoc]

theorem path_bits {t : Array LZ77Token} {s w : Nat} {p : Segment.Plan}
    (hs : 0 < s) (ht : 0 < t.size)
    (hp : Segment.Path (direct t s) w (count t s) p) :
    sharedPartitionBits t (cuts p s) 0 = p.bits := by
  generalize eq : count t s = n at hp
  unfold count at eq
  have lo := (Nat.le_div_iff_mul_le hs).mp (Nat.le_of_eq eq.symm)
  have hi := (Nat.div_lt_iff_lt_mul hs).mp (show (t.size+s-1)/s < n+1 by omega)
  rw [Nat.add_mul, Nat.one_mul] at hi
  cases hp with
  | start => simp at hi; omega
  | @edge i _ q hq lt le =>
    have hi' := Nat.mul_le_mul_right s (show i+1 ≤ n by omega)
    rw [Nat.add_mul, Nat.one_mul] at hi'
    rw [show cuts (Segment.extend (direct t s) i n q) s =
        cuts q s ++ [n*s] by simp [cuts, Segment.extend], prefix_bits hs hq (by omega)]
    rw [sharedPartitionBits]
    simp only [List.headD_cons, Nat.max_eq_left (show i*s+1 ≤ n*s by omega),
      Nat.min_eq_right (show t.size ≤ n*s by omega), ge_iff_le, Nat.le_refl, ↓reduceIte]
    have e : t.extract (i*s) (n*s) = t.extract (i*s) t.size := by
      rw [← Array.extract_append_extract (as := t) (i := i*s) (j := t.size) (k := n*s) |>.trans
        (by rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] : _ = t.extract (i*s) (n*s))]
      rw [Array.extract_eq_empty_of_le (as := t) (i := t.size) (j := n*s) (Nat.min_le_right _ _),
        Array.append_empty]
    simp only [Segment.extend, direct, e]
    rfl

/-- The DP's optimum is also an optimum for lean-zip's own cut-list scorer. -/
theorem scorer_optimal (d : ByteArray) (s w : Nat) (hs : 0 < s) (hw : 0 < w)
    (ht : 0 < (lz77OptimalIter d).size) :
    let t := lz77OptimalIter d
    let p := plan t s w
    sharedPartitionBits t (cuts p s) 0 = p.bits ∧
      ∀ q, Segment.Path (direct t s) w (count t s) q →
        p.bits ≤ sharedPartitionBits t (cuts q s) 0 := by
  obtain ⟨hp, ho⟩ := grid_optimal d s w hw
  exact ⟨path_bits hs ht hp, fun q hq => (path_bits hs ht hq).symm ▸ ho q hq⟩

#print axioms scorer_optimal
#print axioms prices_eq
#print axioms grid_optimal
#print axioms roundtrip
#print axioms no_regression
end Zip.Native.Deflate.Grid
