import Lean.Environment

/-! Offline replay helper. Read the direct dependencies of each supplied
cache object using the pinned Lean implementation of its file format. -/

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let file : System.FilePath := row.trimAscii.toString
    let (md, _) ← Lean.readModuleData file
    let names := md.imports.toList.map (fun entry => toString entry.module)
    output.putStrLn (String.intercalate " " names)
    output.flush
