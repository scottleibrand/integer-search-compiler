import Trial
open Zip.Native.Deflate Zip.Native.Deflate.Grid

-- The same level-10 token stream is reused for all policies.
@[noinline] def measureCuts (d : ByteArray) (t : Array LZ77Token) (method : Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let cs := if method == 0 then fixedCadenceCuts sharedTokChunk t.size
            else if method == 1 then chooseSplitsArbitrated t
            else cuts (plan t 4096 8) 4096
  let result := encode d t cs
  let size := result.size
  let stop ← IO.monoNanosNow
  IO.println s!"{method},{size},{stop-start}"

def main (args : List String) : IO Unit := do
  for file in args do
    let d ← IO.FS.readBinFile file
    let t := lz77OptimalIter d
    for r in [:4] do
      for i in [:3] do
        IO.print s!"{file},{r},"
        measureCuts d t ((i+r)%3)
