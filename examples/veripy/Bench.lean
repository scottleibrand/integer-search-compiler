
-- Timing and input plumbing are separate from the proved functions.
def main : IO Unit := do
  let inp ← IO.getStdin
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    let data := (s.trimAscii.toString.splitOn " ").map String.toInt!
    match data with
    | mode :: limit :: n :: values =>
      let xs := values.take n.toNat
      let ys := values.drop n.toNat
      let run := if mode == 0 then delayed else if mode == 1 then guarded else sortedCount
      let t ← IO.monoNanosNow
      let result := run xs ys limit
      let u ← IO.monoNanosNow
      match result with
      | .ok answer => IO.println s!"{answer} {u-t}"
      | .error _ => throw (IO.userError "unexpected error")
      (← IO.getStdout).flush
    | _ => throw (IO.userError "bad input")
