import V15
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut mods := #[]
  let mut thms := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`HFSplit).isPrefixOf m || (`Paper).isPrefixOf m || (`V14).isPrefixOf m || (`NonKTrivial).isPrefixOf m || (`V15).isPrefixOf m do continue
    unless mods.contains m do mods := mods.push m
    if let .axiomInfo _ := ci then throwError "New axiom: {n}"
    if let .thmInfo _ := ci then thms := thms + 1
    names := names.push (n, m)
  for (n, m) in names.qsort (fun a b => Name.quickLt a.1 b.1) do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom: {a} in {n}"
    IO.println s!"{m}\t{n}\t{axs}"
  IO.println s!"PASS: {mods.size} modules, {names.size} declarations including generated declarations, {thms} theorem entries."
