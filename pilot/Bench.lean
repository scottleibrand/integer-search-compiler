import Std
-- Timed compiled Lean control, not the model interpreter.
@[noinline] def liftRow (row : Array UInt64) (start : UInt64) : UInt64 × UInt64 := Id.run do
  let mut high : UInt64 := 0
  let mut last := start
  for val in row do
    if val < last then high := high+1
    last := val
  return (last,high)

def main : IO Unit := do
  for n in [256,4096,65536] do
    let xs := (Array.range n).map fun i => (i.toUInt64 + 1)*0x9e3779b97f4a7c15
    let mut total : UInt64 := 0
    let mut last := (0,0)
    let t ← IO.monoNanosNow
    for j in [0:128] do
      let pair := liftRow xs j.toUInt64
      last := pair
      total := total + pair.2
    let dt := (← IO.monoNanosNow) - t
    IO.println s!"{n} {dt} {last.1} {total}"
