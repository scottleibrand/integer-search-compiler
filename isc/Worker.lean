-- Tag 2 keeps the independent path. Tag 3 requests a batch with plan counts.
def unpack (s : String) : Option (List Int) :=
  if s.isEmpty then some [] else (s.splitOn ",").mapM String.toInt?

def parseCall (s : String) : Option Call := do
  let id :: candidate :: args ← pure (s.splitOn ";") | none
  let i ← id.toNat?
  let r ← args.mapM unpack
  let p ← if candidate.isEmpty then some none else candidate.toInt?.map some
  return ⟨i, r.toArray, p⟩

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parts := line.trimAsciiEnd.toString.splitOn "|"
    let tag := parts.headD ""
    let calls := parts.tail.map parseCall
    let sharing := tag.startsWith "3:"
    let (answers, stats) := if sharing then runBatch calls else (calls.map (answer dispatch), [])
    let results := answers.map fun x => (x.map toString).getD "pass"
    let counts := stats.map fun (n,u,w) => s!"{n},{u},{w}"
    let fields := if sharing then String.intercalate ";" counts :: results else results
    out.putStrLn (String.intercalate "|" (tag :: fields) ++ "|end")
    out.flush
