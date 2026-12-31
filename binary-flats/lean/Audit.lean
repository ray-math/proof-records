import Lean
import ProofLab

/-!
# 공리 감사 (Audit)

`lake build`의 기본 대상이다. `ProofLab` 아래 모듈의 모든 선언을 훑어서
표준 공리(`propext`, `Classical.choice`, `Quot.sound`) 밖의 공리를 쓰면 빌드를 실패시킨다.

잡는 것
* `sorry` / `admit` (`sorryAx` 공리로 나타난다)
* `native_decide` (컴파일러를 믿는 보조 공리로 나타난다)
* 저장소 안에서 새로 선언한 `axiom`

이 파일은 `ProofLab`이 아닌 별도 라이브러리라 감사 대상에서 빠진다.
-/

open Lean Elab Command

namespace ProofLabAudit

/-- 허용하는 공리. Mathlib이 쓰는 표준 공리 세 개뿐이다. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `ProofLab` 모듈의 모든 선언을 감사한다. 문제가 있으면 오류로 빌드를 멈춘다. -/
elab "#audit_prooflab" : command => do
  let env ← getEnv
  let mut problems : Array String := #[]
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  for (modName, modData) in env.header.moduleNames.zip env.header.moduleData do
    unless (`ProofLab).isPrefixOf modName do continue
    if modName.toString.startsWith "ProofLab.Erdos1011" then
      throwError m!"기본 라이브러리에서 독립 인증서를 불러옴: {modName}"
    modules := modules + 1
    for ci in modData.constants do
      let n := ci.name
      match ci with
      | .axiomInfo _ => problems := problems.push s!"{n}: 저장소 안에서 선언한 axiom"
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        checked := checked + 1
        let axs ← collectAxioms n
        let bad := axs.filter (fun ax => !allowedAxioms.contains ax)
        unless bad.isEmpty do
          problems := problems.push s!"{n}: 허용되지 않은 공리 {bad.toList}"
      | _ => pure ()
  if checked == 0 then
    throwError "감사할 선언을 하나도 찾지 못했다. Audit.lean의 모듈 필터를 확인할 것."
  unless problems.isEmpty do
    let lines := problems.qsort (· < ·) |>.toList
    throwError m!"공리 감사 실패 ({problems.size}건):\n{String.intercalate "\n" lines}"
  logInfo m!"공리 감사 통과: ProofLab 모듈 {modules}개, 선언 {checked}개"

end ProofLabAudit

#audit_prooflab
