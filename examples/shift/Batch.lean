-- Supplemental end-to-end experiment. Each job compares the same small
-- sample with a prefix of a larger sample. The nested estimates are dependent.
def main : IO Unit := do
  let inp ← IO.getStdin
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    let fields := (s.trimAscii.toString.splitOn " ").map String.toNat!
    match fields with
    | m :: d :: count :: values =>
      let x := (values.take m).map Int.ofNat
      let y := (values.drop (m+count)).map Int.ofNat
      let ys := ((values.drop m).take count).map fun n => y.take n
      let start ← IO.monoNanosNow
      let result := ShiftCI.intervals solve x ys d
      let stop ← IO.monoNanosNow
      let data := result.map fun pair => match pair with
        | some (a,b) => [a,b]
        | none => []
      IO.println s!"{stop-start} {data}"
      (← IO.getStdout).flush
    | _ => throw (IO.userError "bad input")
