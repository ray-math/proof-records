import Lean
import ProofLab.Erdos1011S8EqSemanticCompact

/- The input propositions in Compact were factored into named definitions to
   avoid expensive elaboration of the full context in one command. Recover
   the literal original kernel type by unfolding exactly those 30 definitions
   in the Pi domains. The ordinary kernel declaration checks the already
   verified Compact proof against that expanded type. No assumptions added. -/

open Lean Elab Command

private partial def erdos1011ExpandPremiseDomains (env : Environment) : Expr → Except String (Expr × Nat)
  | .forallE n dom body bi => do
    let (dom', count) ← match dom.getAppFn with
      | .const nm us =>
        if nm.toString.startsWith "erdos1011S8EqPremise_" then
          match env.find? nm with
          | some (.defnInfo d) =>
            pure ((d.value.instantiateLevelParams d.levelParams us).beta dom.getAppArgs, 1)
          | _ => throw "Expected a named premise definition"
        else pure (dom, 0)
      | _ => pure (dom, 0)
    let (body', rest) ← erdos1011ExpandPremiseDomains env body
    pure (.forallE n dom' body' bi, count + rest)
  | e => pure (e, 0)

run_cmd do
  let info ← getConstInfo `erdos1011_s8eqValuation_satisfies_rows_compact
  let env ← getEnv
  let (ty, count) ← match erdos1011ExpandPremiseDomains env info.type with
    | .ok result => pure result
    | .error msg => throwError msg
  unless count == 30 do
    throwError "Unexpected number of named input propositions: {count}"
  -- Ordinary theorem declaration: the kernel checks the proof's type is
  -- definitionally equal to the expanded statement, not a new assumption.
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := `erdos1011_s8eqValuation_satisfies_rows_expanded
    levelParams := info.levelParams
    type := ty
    value := mkConst info.name (info.levelParams.map Level.param) })
  logInfo m!"Expanded and kernel-checked {count} original premise domains"

#print axioms erdos1011_s8eqValuation_satisfies_rows_expanded
