-- Each field is an integer or a comma-separated sequence of integers.
def unpack (s : String) : Option (List Int) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM String.toInt?

def respond (s : String) : Option Int := do
  let id :: args ← pure (s.trimAsciiEnd.toString.splitOn ";") | none
  let i ← id.toNat?
  let r ← args.mapM unpack
  dispatch i r.toArray

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match respond line with
    | some n => out.putStrLn (toString n)
    | none => out.putStrLn "pass"
    out.flush
