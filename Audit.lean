import Conformability
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Conformability).isPrefixOf env.header.moduleNames[idx]! do continue
    if info.isAxiom then throwError "New project axiom: {name}"
    if !info.isTheorem then continue
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do throwError "{name} uses {axiomName}"
    count := count + 1
  if count == 0 then throwError "No Conformability theorem was audited"
  logInfo m!"Audited {count} local theorem declarations and their transitive axioms."
