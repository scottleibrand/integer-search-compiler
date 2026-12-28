namespace ShiftCI

theorem actual (x : List Int) (ys : List (List Int)) (d : Nat) :
    intervals solve x ys d = ys.map (fun y => brute x y d) :=
  intervals_ok solve correct x ys d

#print axioms actual
#print axioms correct
#print axioms order_spec

def bench (line : String) : IO Unit := do
  let fields := (line.trimAscii.toString.splitOn " ").map String.toNat!
  match fields with
  | 0 :: m :: data =>
    let a := data.toArray
    let jobs := (List.range (data.length / 2)).map fun i => (a[2*i]!, a[2*i+1]!)
    let start ← IO.monoNanosNow
    let values := solve m jobs
    let stop ← IO.monoNanosNow
    IO.println s!"{stop-start} {values}"
  | 1 :: m :: d :: values =>
    let x := (values.take m).map Int.ofNat
    let y := (values.drop m).map Int.ofNat
    let start ← IO.monoNanosNow
    let result := intervals solve x [y] d
    let stop ← IO.monoNanosNow
    match result with
    | [some (a,b)] => IO.println s!"{stop-start} [{a},{b}]"
    | [none] => IO.println s!"{stop-start} []"
    | _ => throw (IO.userError "wrong number of intervals")
  | _ => throw (IO.userError "bad case")
end ShiftCI

def main : IO Unit := do
  let inp ← IO.getStdin
  repeat
    let s ← inp.getLine
    if s.isEmpty then break
    ShiftCI.bench s
    (← IO.getStdout).flush
