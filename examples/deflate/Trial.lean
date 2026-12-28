import Segment
import Zip.Native.DeflateDynamic

namespace Zip.Native.Deflate.Grid

abbrev Hist := Array Nat × Array Nat

def bits (f : Hist) : Nat :=
  let l := dynamicCodeLengths f.1 f.2
  3 + (writeDynamicHeader BitWriter.empty l.1 l.2).bitLength +
    symbolBitCount f.1 f.2 l.1.toArray l.2.toArray

def count (t : Array LZ77Token) (s : Nat) := (t.size + s - 1) / s

def fromTiles (a : Array Hist) (i j : Nat) :=
  bits (Segment.total a mergeEOBFreqsP (tokenFreqsP #[]) i (j-i))

def prices (t : Array LZ77Token) (s : Nat) : Segment.Cost :=
  let a := Segment.tiles (t.map packTok) s (count t s) tokenFreqsP
  fun i j => bits (Segment.total a mergeEOBFreqsP (tokenFreqsP #[]) i (j-i))

def plan (t : Array LZ77Token) (s w : Nat) : Segment.Plan :=
  -- Build eagerly here. Lean eta-expands a function returning a cost
  -- closure and can otherwise reconstruct every tile on every edge.
  let a := Segment.tiles (t.map packTok) s (count t s) tokenFreqsP
  Segment.solve (fromTiles a) w (count t s)

def cuts (p : Segment.Plan) (s : Nat) : List Nat :=
  p.ends.reverse.map (· * s)

def encode (d : ByteArray) (t : Array LZ77Token) (cs : List Nat) :=
  deflateDynamicBlocksSharedAtTokens d t (fun _ => cs)

def candidate (d : ByteArray) (s w : Nat) : ByteArray :=
  let t := lz77OptimalIter d
  encode d t (cuts (plan t s w) s)

def guarded (d : ByteArray) (s w : Nat) : ByteArray :=
  let base := deflateRaw d 10
  if s = 0 ∨ w = 0 ∨ d.size = 0 ∨ d.size > optimalMaxSize then base
  else Bridge.keep base (candidate d s w)

end Zip.Native.Deflate.Grid
