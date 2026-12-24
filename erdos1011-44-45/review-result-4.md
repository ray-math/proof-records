# Erdős #1011 n=44·45 재검토 4 — 공리와 소스 검색

2026-12-24 · OpenAI Codex (GPT-6) · [검토 커밋 ad7c71d](https://github.com/ray-math/proof-records/tree/ad7c71d19450dd681dd46db6ee6e556d49d24539/erdos1011-44-45)

**소스 검색은 통과했다. 전체 소스로 빌드한 두 최종 정리의 공리 목록은 확인 불가다.** 배치 모듈은 grep 결과만 확인했다. 본문 열람과 전체 재빌드는 하지 않았다.

## 1. 공리 확인 — 확인 불가

두 최종 정리의 공리 출력 명령은 [Hard44 778행](ProofLab/Erdos1011Hard44.lean#L778)과 [Branches4544 1043행](ProofLab/Erdos1011Branches4544.lean#L1043)에 있다.

[보고서 158–165행](report.md#L158-L165)은 두 정리에서 `propext`, `Classical.choice`, `Quot.sound`만 출력됐고 `sorryAx`가 없었다고 기록한다. 같은 기록에 따르면 이 출력은 배치 모듈 1,736개를 빈 스텁으로 교체한 클라우드 빌드에서 얻었다. Mac mini의 2,201개 모듈 전체 빌드에는 같은 환경에서 얻은 공리 출력이 첨부되지 않았다.

검토 폴더에 `STATUS.md`, 공리 출력 원본, 빌드된 `.olean`이 없어 이번에는 `#print axioms`를 재실행하지 못했다. **스텁 없이 빌드한 동일 커밋의 환경**에서 다음 두 출력을 한 번에 보존하면 이 항목을 판정할 수 있다.

```lean
import ProofLab.Erdos1011Hard44
#print axioms erdos1011_exact_44
#print axioms erdos1011_exact_45
```

## 2. 금지어 grep — 통과

`erdos1011-44-45/`에서 Git이 추적하는 Lean 파일 **2,287개**(`ProofLab/` 2,201개, `vendor/` 86개)를 검색했다.

```sh
git grep -nE 'sorry|admit|native_decide|axiom' -- '*.lean'
git grep -nwE 'sorry|sorryAx|admit|native_decide|axiom' -- '*.lean'
```

첫 검색은 57행과 일치했다. 44행은 `#print axioms`, 6행은 영어 단어 `admits`, 나머지 7행은 주석·진단 문자열·공리 검사 변수였다. 단어 단위 검색은 아래 4행과 일치했다.

| 위치 | 일치 내용 |
|---|---|
| [Erdos1011Pricing.lean 22행](ProofLab/Erdos1011Pricing.lean#L22) | 주석에서 `native_decide`를 설명한다. |
| [R5Kernel/Audit.lean 13–14행](vendor/erdos1011/Vendor/R5Kernel/Audit.lean#L13-L14) | 감사 규칙을 설명하는 주석에 `axiom`과 `sorryAx`가 있다. |
| [같은 파일 21행](vendor/erdos1011/Vendor/R5Kernel/Audit.lean#L21) | 로그 문자열에 `sorryAx=0`이 있다. |

[보고서 160행](report.md#L160)의 “grep 0건”은 “Lean 소스에서 `sorry`·`admit`·`native_decide` 사용 및 새 `axiom` 선언 발견 0건”으로 고치면 재현 결과와 일치한다.

**전체 판정 — 공개 소스의 금지어 검사는 통과했다. 두 정리가 표준 공리 세 개에만 의존한다는 독립 확인은 전체 빌드의 공리 출력을 확보할 때까지 보류한다.**
