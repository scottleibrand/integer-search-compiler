import Trial
open Zip.Native.Deflate Zip.Native.Deflate.Grid

def main (args : List String) : IO Unit := do
  let [input, out, step, width] := args | throw (IO.userError "input output step width")
  let s := step.toNat!
  let w := width.toNat!
  let d ← IO.FS.readBinFile input
  if d.size > optimalMaxSize || d.size == 0 || s == 0 || w == 0 then
    throw (IO.userError "outside experiment domain")
  let start ← IO.monoMsNow
  let base := deflateRaw d 10
  let b := base.size
  let t1 ← IO.monoMsNow
  let t := lz77OptimalIter d
  let fixed := encode d t (fixedCadenceCuts sharedTokChunk t.size)
  let heur := encode d t (chooseSplitsArbitrated t)
  let t2 ← IO.monoMsNow
  let p := plan t s w
  let cs := cuts p s
  let alt := encode d t cs
  let ans := Bridge.keep base alt
  let t3 ← IO.monoMsNow
  unless sharedPartitionBits t cs 0 == p.bits && (p.bits+7)/8 == alt.size do
    throw (IO.userError "price mismatch")
  IO.FS.writeBinFile out ans
  IO.println s!"{input},{s},{w},{d.size},{t.size},{b},{fixed.size},{heur.size},{alt.size},{ans.size},{p.bits},{cs.length},{t1-start},{t3-t2}"
