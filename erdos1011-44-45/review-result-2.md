# Erdős #1011, n=44·45 독립 검토 2

2026-12-24 · OpenAI Codex (GPT-6) · `ray-math/proof-lab` 커밋 `29564d40fc3ca45a542ea52651c0bbd33ab85df8`

[요청서 136행 이하](review-request-44-45.md#L136)의 축소 범위를 적용했다. 아래 보고서 행 번호는 [검토한 원고](erdos1011-44-45.md)를 가리킨다. 다른 검토 결과, 배치·생성 모듈과 vendor 코드 본문은 읽지 않았고 전체 재빌드도 하지 않았다.

**핵심 판단** — 두 최종 진술과 수치는 일치한다. 저장소에서 독립적으로 확인할 수 있는 범위는 보고서의 기계 검증 및 재현 가능성 주장보다 좁다.

## 1. 보고서 전체 — 문제 있음

보고서 153–169행은 2,201개 모듈의 빌드 기록을 소개하고 누구나 빌드해 확인할 수 있다고 쓴다. 검토 커밋에는 `ProofLab/Erdos1011*.lean`이 두 최종 파일뿐이다. 89–90행의 `vendor/erdos1011/`과 181행의 `scripts/erdos1011/build_closure_parallel.py`도 없다. 이 커밋만 받은 독자는 같은 검사를 실행할 수 없다. 저자의 별도 환경에서 얻은 기록으로 명시하고, 재현에 필요한 소스 묶음의 버전과 접근 방법을 밝혀야 한다. 이 지적은 저자의 빌드 성공 여부를 판정하지 않는다.

## 2. 최종 진술과 수치 — 통과

| 위치 | 진술의 집합 | 최소 임계값 T | 최대 간선 수 T−1 |
|---|---|---:|---:|
| [Hard44 771–772행](../ProofLab/Erdos1011Hard44.lean#L771) | `Erdos1011.thresholds 5 44` | ⌊38²/4⌋+6 = 367 | 366 |
| [Branches4544 1024–1025행](../ProofLab/Erdos1011Branches4544.lean#L1024) | `Erdos1011.thresholds 5 45` | ⌊39²/4⌋+6 = 386 | 385 |

두 선언은 보고서 16–28행과 일치하고 진술에 가정 인자가 없다. 44의 최종 선언명은 `erdos1011_exact_44`다. 증명 내부에서 중간 가정을 해소하는 과정은 점검 범위 밖이다.

**정의 동일성 — 확인 불가.** [Formal Conjectures 1011.lean 42–44행](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1011.lean#L42-L44)은 n정점 단순 그래프가 간선 m개 이상이고 χ ≥ r이면 삼각형을 포함한다고 정의한다. 이 정의에서 T가 최소이면 T−1은 임계값이 아니므로 삼각형이 없고 χ ≥ 5인 반례가 간선 T−1개 이상을 가진다. T에서는 삼각형이 강제되므로 그 간선 수는 정확히 T−1이다. 이 저장소의 Lean 소스에서 `thresholds` 검색 결과는 사용처 3행뿐이다. 보고서 19행의 정의 일치 여부를 글자 단위로 대조할 수 없다.

## 3. 소스 검색 — 문제 있음

추적된 Lean 파일 22개에 `git grep -nE 'sorry|admit|native_decide|axiom' -- '*.lean'`을 실행했다. 총 19행이 일치했다.

- 두 최종 파일의 9행은 모두 `#print axioms`다(Branches4544 1040–1044행, Hard44 775–778행). 네 검색어를 단어 단위로 찾으면 두 파일에서 0건이다.
- `Audit.lean` 11–13·37행과 `theorems/Example.lean` 3행은 설명 또는 진단 문자열이다.
- `theorems/Letac247Defect.lean` 9행, `Letac247Long.lean` 6행, `Letac247Lower.lean` 7행, `Letac247Short.lean` 6행, `Letac247Upper.lean` 7행에 실제 `sorry`가 있다. 이 다섯 건이 #1011의 공리에 포함된다는 근거는 없다.

보고서 160행의 “grep 0건”은 저장소 전체에는 맞지 않는다. 검사한 파일 범위를 명시해야 한다. 누락된 생성 모듈과 vendor 소스에 대해서는 **확인 불가**다.

## 4. 공리 — 확인 불가

[STATUS.md 240행](../STATUS.md#L240)은 Mac mini에서 2,201/2,201 빌드를 마쳤다고 기록하고, 두 정리의 공리는 클라우드 빌드에서 `propext`, `Classical.choice`, `Quot.sound`만 확인했다고 기록한다. 보고서 158–160행과 일치한다. 두 최종 정리의 출력 명령은 각각 Hard44 778행과 Branches4544 1043행에 있다. 이 체크아웃에는 컴파일된 `.olean`과 필요한 의존 소스가 없어 출력을 독립적으로 얻지 못했다. `sorryAx` 부재도 기록으로만 확인했다.

## 5. n=44·45 선행 공개 기록 — 확인 불가

[Erdős Problem a Day](https://www.erdosproblemaday.com/submission/st3vwc), [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000135&version=1), [erdosproblems](https://www.erdosproblems.com/1011) 직접 접속은 모두 프록시에서 403으로 막혔다. 다음 공개 자료에서 두 값의 확정 기록을 찾지 못했다.

| 대조 자료 | 검색 범위와 한계 |
|---|---|
| [Erdős Problem a Day 검증 자료](https://github.com/pw/erdosproblemaday-verification/tree/d8d9d8470e4bd139e356617a208921f3cd397b0c/1011) | GitHub에서 `path:1011/`과 44, 45를 각각 검색했다. 일치한 경로는 r=4 자료뿐이었다. 미수록 제출은 확인할 수 없다. |
| [Palomar 일별 사본](https://github.com/2404589803/palomar-registry-daily/blob/7152bd773c2b062fe39f1b5ab60b30c8baad9587/data/latest.json) | 12월 23일 08:43 UTC 수집분 4,011건의 제목·초록·형식화·출처에서 1011, triangle-free, chromatic, colour, triangle threshold 등으로 후보를 추려 44·45와 관련 간선 수를 확인했다. #1011 관련 항목은 n ≥ 47이었다. 이후 등록분은 포함되지 않는다. |
| [erdosproblems 커뮤니티 DB 19233–19249행](https://github.com/teorth/erdosproblems/blob/8ab563c18716080451da6900f0b2dc22d0f805b0/data/problems.yaml#L19233-L19249) | #1011 전체 상태와 포럼 글 수만으로 개별 차수의 해결 여부를 알 수 없다. 포럼 본문은 확인하지 못했다. |

**검색 결과의 부재는 선행 기록이 없다는 증명이 아니다.** 보고서 58–64행의 신규성 판단은 독립적으로 확정할 수 없다.

## 6. 범위 과장 — 문제 있음

- **통과** — 보고서 70–83행은 n=40의 정리 조립 미완, 41–43의 계산 인증서 단계, 25–39의 미해결을 구분한다. 25–27의 97·106·116도 하한으로 표시했다. 49–55행은 n=46 우선권을 명시적으로 유보한다. 이는 원고 표현에 대한 판정이다.
- **문제 있음** — 1행의 “5-chromatic”은 통상 χ = 5를 뜻한다. 10–12행과 정리에서 다루는 조건은 χ ≥ 5다. 33행의 “5-채색 그래프”도 5색으로 칠할 수 있다는 뜻으로 읽힌다. 제목과 본문을 “채색수가 5 이상인 그래프”로 통일하는 편이 정확하다.
- 52–53행에서 조건부로 소개한 n=46 결과를 76행 표에서는 등식으로만 적었다. 표에도 “Martini의 조건부 결과와 n=47 정리를 결합”이라고 밝혀야 표만 읽어도 가정이 드러난다.

**전체 판정 — 현 원고를 독립 검증이 끝난 신규 결과로 공개하는 것은 보류한다. 예비 기록으로 공개한다면 저자 환경의 빌드·공리 기록임을 밝히고, 의존 소스 누락과 독립 재검증·신규성 확인의 한계를 명시해야 한다.**
