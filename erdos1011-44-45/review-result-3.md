# 점검 결과 3: 공리 확인과 grep 재검증 (Erdős #1011, n=44·45)

- 확인한 날짜: 2026-12-24
- 에이전트: Claude Code (`review-result-1.md`를 쓴 에이전트의 재검증)
- 기준 커밋: `ray-math/proof-records` `ad7c71d`
- 범위: grep과 공리 확인만. 배치 모듈 본문은 읽지 않았고 재빌드하지 않았다.
  `review-result-2.md`는 읽지 않았고, `report.md`는 공리 관련 줄만 검색해서 봤다.

## 요약

| 항목 | 판정 |
|---|---|
| 의존 소스가 모두 있는가 | **통과** |
| `sorry`/`admit`/`native_decide`/새 `axiom` grep | **통과** |
| `thresholds` 정의가 Formal Conjectures와 같은가 | **통과** |
| `#print axioms` 직접 실행 | **확인 불가** (전체 빌드가 필요해 실행하지 않음) |

## 1. 의존 소스: 통과

import 줄만 따라가 폐포를 계산했다.

| 루트 | ProofLab 모듈 | vendor 모듈 | 빠진 모듈 |
|---|---|---|---|
| `Erdos1011Hard44` | 2,201 | 84 | 0 |
| `Erdos1011Branches4544` | 1,314 | 84 | 0 |

- 2,201은 보고서의 수와 같다. vendor 84개는 여기에 포함되지 않으므로 전체는 2,285개다.
- 최종 파일 두 개는 1차 점검 때의 파일과 바이트 단위로 같다.
- 이로써 `review-result-1.md` 1-a의 소스 누락은 해소됐다.

## 2. grep: 통과

`*.lean` 2,287개 전체를 검색했다.

- `sorry`, `admit`, `native_decide`, `axiom`, `sorryAx`가 단어로 나온 곳은 4줄이다.
  셋은 주석이거나 메시지 문자열이고, 하나는 `native_decide`를 쓰지 않는 이유를
  적은 주석이다(`ProofLab/Erdos1011Pricing.lean:22`). 증명이나 선언에 쓰인 곳은 없다.
- 공리나 컴파일러 신뢰를 들여올 수 있는 다른 경로도 0건이다: `bv_decide`,
  `decide +native`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`,
  `csimp`, `unsafe`, `skipKernelTC`, `addDecl`, `stop`, `exact?`, 새 `macro`/`elab`.
  (`ofReduceBool`은 위 `Pricing.lean:22` 주석에만 나온다.)
- 계산 검사는 `decide +kernel`이다. `decide`의 다른 옵션은 쓰이지 않았다.
- `run_cmd`는 모두 vendor의 `checkStandardAxioms` 호출이다. 표준 3개 밖의 공리가
  있으면 오류를 내는 검사라서, 신뢰를 추가하지 않는다.

참고: 보고서의 "grep 0건"은 엄밀히는 "주석과 문자열을 빼면 0건"이다.

## 3. `thresholds` 정의: 통과

`vendor/erdos1011/Proof/Thresholds.lean:32`의 정의는 Formal Conjectures(커밋
`5f2098d`)의 정의와 글자 단위로 같다. 1차 점검의 "확인 불가"가 해소됐고, 두 정리의
진술은 r=5, n=44·45 경우와 정확히 맞는다.

## 4. 공리

**직접 실행: 확인 불가.** `#print axioms erdos1011_exact_44`와
`erdos1011_exact_45`를 실행하려면 폐포 전체를 빌드해야 한다. 지정된 범위 밖이라
실행하지 않았다. 레포에 빌드 로그나 공리 출력 원문은 없다.

**소스에서 말할 수 있는 것.** 폐포가 빠짐없이 있고 공리를 추가하는 구문이 grep에서
나오지 않았다. 따라서 이 소스가 고정된 Lean·Mathlib 4.37.1에서 오류 없이 빌드된다면,
출력은 표준 3개(propext, Classical.choice, Quot.sound)를 벗어나지 않을 것으로
판단한다. 이것은 grep에 근거한 판단이며 실행 결과가 아니다. 빌드가 성공한다는 것도
이번에 확인하지 않았다.

**작성자 기록.** 보고서 161~164행은 공리 출력이 배치 모듈 1,736개를 빈 스텁으로
바꾼 클라우드 빌드에서 나왔고, 전체 빌드와 공리 출력을 한 기계에서 함께 얻은
기록은 없다고 밝힌다. 1차 점검에서 지적한 내용이 반영됐다.

## 전체 판정

grep과 소스 완전성에서는 공개를 막을 문제를 찾지 못했다. 남은 것은 실행 기록이다.
전체 빌드가 있는 기계에서 `Erdos1011Branches4544`와 `Erdos1011Hard44`를 다시
컴파일해 `#print axioms` 출력 원문을 레포에 남기면 된다. 그 전까지는 "공리 출력은
작성자 기록이며 독립 재현되지 않음"이라는 고지를 유지해야 한다.
