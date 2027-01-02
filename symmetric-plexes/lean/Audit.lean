import Lean
import ProofLab

/-!
# Axiom audit

This is a default target of `lake build`. It visits every declaration of the modules `ProofLab.*` and
fails if one of them uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. This
detects `sorry`, `native_decide` and axioms declared in the package.
-/

open Lean Elab Command

namespace ProofLabAudit

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_prooflab" : command => do
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless (`ProofLab).isPrefixOf modName do continue
    modules := modules + 1
    for ci in modData.constants do
      match ci with
      | .axiomInfo _ => problems := problems.push s!"{ci.name}: axiom declared in the package"
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        checked := checked + 1
        let bad := (← collectAxioms ci.name).filter (fun ax => !allowedAxioms.contains ax)
        unless bad.isEmpty do
          problems := problems.push s!"{ci.name}: axioms {bad.toList}"
      | _ => pure ()
  if checked == 0 then
    throwError "No declaration was found to audit."
  unless problems.isEmpty do
    throwError m!"Axiom audit failed:\n{String.intercalate "\n" problems.toList}"
  logInfo m!"Axiom audit passed: {modules} modules, {checked} declarations"

end ProofLabAudit

#audit_prooflab
