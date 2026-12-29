import V15
import Lean

/- Classify every local declaration by reachability from the type or the proof
   of the integrated version of Theorem 2. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[`V15.theorem2]
  let mut seen : NameSet := {}
  let localModule (n : Name) := do
    let i ← env.getModuleIdxFor? n
    let m := env.header.moduleNames[i.toNat]!
    guard ((`HFSplit).isPrefixOf m || (`Paper).isPrefixOf m || (`V14).isPrefixOf m || (`V15).isPrefixOf m || (`NonKTrivial).isPrefixOf m)
    return m
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some _ := localModule n | continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown {n}"
    for u in ci.getUsedConstantsAsSet do
      unless seen.contains u do todo := todo.push u
  IO.println "module\tdeclaration\tV15.theorem2"
  let mut rows : Array String := #[]
  for (n, _) in env.constants do
    let some m := localModule n | continue
    let label := if seen.contains n then "yes" else "no"
    rows := rows.push s!"{m}\t{n}\t{label}"
  for row in rows.qsort (· < ·) do IO.println row
