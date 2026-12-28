-- Protocol 2. One envelope can carry many independent queries.
def unpack (s : String) : Option (List Int) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM String.toInt?

def respond (s : String) : Option Int := do
  let id :: candidate :: args ← pure (s.splitOn ";") | none
  let i ← id.toNat?
  let r ← args.mapM unpack
  if candidate.isEmpty then dispatch i r.toArray
  else verifyProposal i r.toArray (← candidate.toInt?)

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parts := line.trimAsciiEnd.toString.splitOn "|"
    let results := parts.tail.map fun query =>
      match respond query with
      | some n => toString n
      | none => "pass"
    out.putStrLn (String.intercalate "|" (parts.headD "" :: results) ++ "|end")
    out.flush
