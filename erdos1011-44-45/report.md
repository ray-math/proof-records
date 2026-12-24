# Triangle-free graphs of orders 44 and 45 with chromatic number at least 5: exact maximum edges (Erdős Problem #1011)

작성일: 2026-12-24
상태: **n=44, 45는 Lean 형식화 완료·기계 검증됨.** 아래 "검증 수준" 절에
무엇이 검증됐고 무엇이 아닌지 정확히 구분한다. 이 파일은 기존
`paper/erdos1011-40-46.md`(2026-12-20, 계산 인증서 수준 초안)를 대체한다.

## 1. 결과

M₅(n)을 정점 n개, 삼각형이 없고 채색수 χ ≥ 5인 그래프의 최대 간선 수라
하자. 동등하게, 채색수 ≥ 5인 n정점 그래프가 삼각형을 강제하는 최소 간선
수(threshold)는 M₅(n)+1이다.

**정리 (Lean 검증 완료).**

- M₅(44) = 366, 즉 threshold는 367 = ⌊(44−6)²/4⌋ + 6.
- M₅(45) = 385, 즉 threshold는 386 = ⌊(45−6)²/4⌋ + 6.

Lean 진술은 Formal Conjectures의 `thresholds` 정의를 그대로 쓴다.

```lean
theorem erdos1011_exact_45 :
    IsLeast (Erdos1011.thresholds 5 45) ((45 - 6) ^ 2 / 4 + 6)
-- ProofLab/Erdos1011Branches4544.lean

theorem erdos1011_exact_44 :
    IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6)
-- ProofLab/Erdos1011Hard44.lean
```

두 정리 모두 가정(hypothesis) 없이 성립한다. `IsLeast`는 상한(threshold
이상의 간선 수에서는 삼각형 강제)과 하한(sharpness: 간선 하나 적은
삼각형 없는 5-채색 그래프 존재)을 함께 주장한다. 하한 구성은 알려진
것이다: Mycielski 그래프 M₅(23정점, 71간선)의 간선 (21,22)를 독립집합
쌍으로 blow-up하면 n ≥ 27에서 정확히 ⌊(n−6)²/4⌋+5개의 간선을 얻으며,
삼각형 없음과 χ ≥ 5가 유지된다. 이 구성은 Agrawal의 `Lower.lean`에
이미 있는 것으로, 우리의 기여가 아니다. 따라서 본 노트의 내용은 전부
상한 M₅(44) ≤ 366, M₅(45) ≤ 385의 증명이다.

## 2. 신규성 고지와 선행 결과

- n ≥ 47의 공식 M₅(n) = ⌊(n−6)²/4⌋+5는 기존 결과다. Kitamura가
  n ≥ 80에서 Lean으로 증명했고, Agrawal이 n ≥ 47까지 확장했다
  (Palomar 등록 PALOMAR-2026-11-28-000008; Formal Conjectures의
  `five_ge_47`은 이 외부 증명을 인용한다).
- n = 22, 23, 24의 값 72, 80, 88은 Goedgebeur의 열거 결과다
  (J. Graph Theory 93 (2020) 34–48; arXiv:1707.07581). n ≤ 21에서는
  삼각형 없는 5-채색 그래프가 없다 (Jensen–Royle).
- **n = 46은 우리가 먼저가 아니다.** Nicolas Fernando Martini가
  2026-12-20 Erdős Problem a Day에 제출했고(2026-12-21 검토),
  Palomar에 PALOMAR-2026-12-23-000135로 등록됐다(2026-12-23 기계 검증).
  그 결과는 n=46의 sharpness witness와, n=47 정리를 가정하면
  IsLeast (thresholds 5 46) 406이라는 조건부 exact 값이다.
  **n=46에 대한 우선권은 주장하지 않는다.** 우리도 n=46 상한을
  2026-12-20에 Lean으로 완성했으나 공개 기록은 Martini가 먼저다.
- 구간 25 ≤ n ≤ 45는 Martini 등록문(2026-12-23) 기준으로도
  "The orders 25 to 45 for r = 5 remain open"이었다.
- **신규성 재확인 (2026-12-24):** Erdős Problem a Day 제출 목록,
  Palomar 등록부(math.CO), erdosproblems.ai, 일반 웹 검색으로
  n=44·45의 공개 기록을 다시 찾았으나, Martini의 n=46 기록 외에
  n=44 또는 45를 확정한 공개 주장은 찾지 못했다. 검색 부재가 완전한
  보증은 아니므로, 외부 공개(Zenodo·등록부·카탈로그 PR) 직전에
  한 번 더 재확인해야 한다.
- **우리의 기여는 n=44와 n=45의 exact 값 확정뿐이다.**

## 3. 아직 끝나지 않은 구간 (정직한 구분)

| n | 값/상태 | 검증 수준 |
|---|---|---|
| 40 | M₅(40) = 294 (주장) | 모듈 빌드 3,337/3,337 완료, **정리 조립 미완** |
| 41 | M₅(41) = 311 (주장) | 계산 인증서 수준, Lean 미완 |
| 42 | M₅(42) = 329 (주장) | 계산 인증서 수준, Lean 미완 |
| 43 | M₅(43) = 347 (주장) | 계산 인증서 수준, Lean 미완 |
| 44 | **M₅(44) = 366** | **Lean 검증 완료** |
| 45 | **M₅(45) = 385** | **Lean 검증 완료** |
| 46 | M₅(46) = 405 (조건부) | Martini 선행 공개 기록: sharpness witness + n=47 정리를 가정한 조건부 exact (위 참조) |
| ≥47 | ⌊(n−6)²/4⌋+5 | Kitamura·Agrawal 기존 결과 |

n=25~39는 여전히 열려 있다. 참고로 공식은 n=25, 26, 27에서 거짓이다
(22정점 극단 그래프의 간선 blow-up으로 M₅(25) ≥ 97, M₅(26) ≥ 106,
M₅(27) ≥ 116이며 공식값은 각각 95, 105, 115). n=28~39에서는 하한
구성이 공식값에 닿지만 상한이 아직 없다. n=40~43의 값은 확정된
정리로 인용해서는 안 된다.

## 4. 방법 개요

### 4.1 Agrawal 축소의 재사용

상한 증명의 뼈대는 Agrawal의 n ≥ 47 증명에서 가져왔다(인프라는
`vendor/erdos1011/`에 Apache-2.0 라이선스·귀속 표기와 함께 vendoring).
핵심 관찰은 n ≥ 47 조건이 구조 단계가 아니라 마지막 수치 부등식에서만
쓰인다는 것이다. 반례(공식값을 초과하는 극단 그래프) H에서 차수합이
최대인 간선 uv를 잡고, u·v 어느 쪽과도 인접하지 않은 잔여 정점 집합
R(s = |R|)과 양쪽 side 정점들의 R-이웃 패턴(support) 족 A, B를 두면

  e(H) ≤ ⌊(n−s)²/4⌋ + e(R) + surplus(A, B),

여기서 surplus = Σ|I| (I ∈ A) + Σ|J| (J ∈ B) − #{교차하는 (I, J) 쌍}이다.
공식이 성립하려면 e(R) + surplus ≤ A(n, s) := ⌊(n−6)²/4⌋ − ⌊(n−s)²/4⌋ + 5
여야 한다. s ≤ 5는 χ ≥ 5와 모순이고, s = 6은 R의 분류로 모든 n에서
닫히며, s ≥ 11은 n ≤ 46에서 차수 평균 논법으로 배제된다. s = 7은
Agrawal의 기존 결합 bound e(R) + surplus ≤ 21로 닫힌다. 따라서 새
작업은 s = 8, 9, 10에서 e(R) + surplus ≤ A(n, s)를 보이는 것이다.

| n | A(n,8) | A(n,9) | A(n,10) |
|---|---|---|---|
| 45 | 43 | 61 | 79 |
| 44 | 42 | 60 | 77 |

잔여 그래프 R은 삼각형이 없고 비이분이라 홀수 사이클 길이
ℓ ∈ {5, 7, 9}를 가지며, 독립수 α(R)와 간선 수 e(R)의 상한(오각형
bound, 외곽 이분법, 모델 부재 열거)으로 경우를 나눈다.

### 4.2 결합 가격 인증서

surplus의 상한은 Agrawal의 가격(price) 보조정리로 얻는다. 독립집합족
U ⊇ A, B와 정수 가격 (a, b)에 대해 행 값 value(U, R, J, a, b)를
계산하면, 모든 행이 2(q+1) 미만일 때 surplus ≤ q이다. n ≥ 47 증명은
U를 사이클 타입만으로 정해지는 universe로 잡고 e(R)과 surplus를 따로
최대화한다. 우리는 두 가지를 조였다.

1. **결합 bound**: U를 실제 잔여 그래프 R의 독립집합족으로 잡는다.
   e(R)이 클수록 U가 줄어 가격 bound가 떨어지므로, e(R)과 surplus의
   분리 최대에서 생기던 손실이 사라진다. 조밀한 갈래에서는 R의
   라벨링 모델을 열거하고(동형 궤도 대표원으로 축소) 모델마다 가격
   검사를 수행한다.
2. **행별 가격 최적화**: 고정된 이항 가격표 대신 행마다 정수 가격
   (a, b)를 최적화한다.

이 둘로 n=45가 닫힌다.

### 4.3 coverage + slack

n=44에서는 가격 보조정리 증명 내부 구조를 쓴다. B를 지배하는 최소
대표원 P에 대해 surplus ≤ weight(P) − slack(P, B)이며, weight(P)는
tight 합집합의 행 값으로 bound된다. 극단 그래프 H가 간선-극대
삼각형-없음(mtf)이라는 점에서 coverage, 즉 모든 잔여 정점이 어떤
B support에 들어간다는 사실이 나온다. tight 합집합이 잔여 전체가
아니면 coverage 때문에 slack ≥ 1이 강제되므로, 비-full 행은 한 단계
느슨한 기준으로 검사하면 된다. 최악 행은 전부 비-full 행이라 일반
갈래 bound가 전부 1씩 내려간다. 이것이 n=44를 닫는다. n=44의
s=10 갈래에는 세 하위경우(ℓ=7 외곽 무간선 e=19, ℓ=5 외곽 무간선
e=15, ℓ=5 cap≤5 e=20)가 남아 `ProofLab/Erdos1011Hard44.lean`에서
별도로 처리한다.

rainbow 조건(χ ≥ 5에서 오는, R의 모든 proper 3-채색마다 양쪽 side에
rainbow support가 존재한다는 조건)과 structured MILP는 n=43 이하에서
필요해지는 도구로, n=44·45 증명에는 쓰이지 않는다. 자세한 기록은
`notes/erdos1011.md`에 있다.

## 5. 검증 수준

- **n=44, 45: Lean 형식화 완료.** 의존 폐포 2,201개 모듈 전체가
  2026-12-24 11:12 KST에 단일 기계(Mac mini)에서 빌드 완료됐다
  (2,201/2,201, failed=0). 최종 파일은
  `ProofLab/Erdos1011Branches4544.lean`과
  `ProofLab/Erdos1011Hard44.lean`이며 커밋 `20e4561`로 푸시됐다.
- 공리 확인: `erdos1011_exact_44`, `erdos1011_exact_45` 모두 표준
  3개(propext, Classical.choice, Quot.sound)만 의존하고 `sorryAx`가
  없다. Lean 소스에서 `sorry`·`admit`·`native_decide` 사용 및 새 `axiom` 선언 발견 0건이다(주석·문자열의 단어 언급 제외, 검증 3·4번 grep 재현).
  정직한 사정: 공리 출력은 클라우드 빌드에서 얻었고, 그 빌드는 배치
  모듈 1,736개를 빈 스텁으로 바꾼 상태였다. 배치 모듈 자체의 검사는
  Mac mini 전체 빌드(2,201/2,201)가 담당한다. 즉 단일 기계에서
  전체 빌드와 공리 출력을 동시에 얻은 기록은 아직 없고, 독립 재현도
  아직 없다.
  즉 계산 검사는 `decide +kernel` 계열로 커널이 직접 재검사하며,
  컴파일러를 신뢰하는 공리는 추가되지 않는다.
- 가격 행 검사와 모델 열거는 생성된 Lean 모듈 안의 유한 검사로
  들어가 있으므로, 외부 솔버(HiGHS 등)를 신뢰할 필요가 없다.
  MILP infeasibility는 n=41, 40에서만 쓰였고 n=44·45와 무관하다.
- 한계: (i) 작업 레포(proof-lab)는 private이며, 레포 안 기록 자체는
  공신력이 없다. 공개 기록은 전용 공개 레포
  https://github.com/ray-math/proof-records 의 `erdos1011-44-45/`
  폴더에 둔다. 신뢰는 누구나 빌드해 확인할 수 있다는 점과, 이후의
  외부 등록·카탈로그 제출에서 온다. (ii) CI 워크플로
  `.github/workflows/ci.yml`은 레포에 있고 실행되지만, 최근 실행은
  `check_sources.py` 단계에서 실패했다(최종 파일 2개가
  `ProofLab.lean`에서 import되지 않고 namespace 밖에 있다는 지적).
  즉 CI가 이 증명을 검증하고 있지는 않다.
  (iii) 신규성 주장은 2026-12-24 검색에 근거하며, 공개 직전
  재확인이 필요하다. (iv) n=40~43은 위 표의 수준까지만 주장한다.

## 6. 재현 방법

Lean 4.37.1 (`lean-toolchain`: `leanprover/lean4:v4.37.1`), Mathlib
v4.37.1.

```bash
lake exe cache get
lake build ProofModules
python3 scripts/erdos1011/build_closure_parallel.py Erdos1011Hard44 4 12 farkas44-build.log
```

폐포는 2,201개 모듈이며, 무거운 모듈이 있어 전체 빌드는 수 시간
단위다(모듈당 수 초~수십 분). 이미 빌드된 모듈은 건너뛰므로 중단 후
재실행하면 이어서 돈다. 빌드 후 공리 확인은 두 파일 끝의
`#print axioms` 출력으로 한다.

계산 인증서 스크립트(수치 재현용, Lean 빌드와 별개):

- 하한 구성 검증: `scripts/erdos1011/constructions.py`
- n=45: `scripts/erdos1011/pricing45.py` (약 2분)
- n=44: `scripts/erdos1011/pricing44.py` (약 50초)

상세 기록(갈래별 수치, 실패한 접근, 빌드 이력)은 `notes/erdos1011.md`와
`STATUS.md`에 있다.

## 7. 참고문헌

- Erdős 문제 #1011: https://www.erdosproblems.com/1011
- Martini, n=46 선행 기록: Palomar PALOMAR-2026-12-23-000135,
  https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000135&version=1
  및 Erdős Problem a Day 제출(2026-12-20, 검토 2026-12-21),
  https://www.erdosproblemaday.com/submission/st3vwc
- Agrawal, n ≥ 47 확장: Palomar PALOMAR-2026-11-28-000008,
  https://github.com/prabhavag/erdos-1011-five-colour
- Kitamura, r=4 및 r=5 n ≥ 80 Lean 증명:
  https://github.com/KitaKen1/erdos-1011-lean
- Goedgebeur, (5,n)-그래프 열거: arXiv:1707.07581,
  J. Graph Theory 93 (2020) 34–48
- Formal Conjectures, Erdős #1011:
  https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/«1011»/

## 8. 독립 검증

서로 다른 에이전트 2개에게 독립 검증을 맡겼다
(검증 요청 정리). 결과가 나오면 이 절에 포함한다.

- 1번 에이전트 (Claude Code, 2026-12-24): `review-result-1.md`.
  판정 요약: 정리 진술·숫자 통과, 하한 366/385 독립 재현, 신규성은
  Palomar에서 기록 없음(두 사이트는 접속 불가로 확인 불가). 가장 큰
  문제는 의존 소스가 레포에 없어 제3자 검증이 불가능하다는 것이었고,
  이는 폐포 2,201개 모듈·vendor·scripts를 업로드해 해소했다.
  전체 판정 원문은 결과 파일 참조.
- 2번 에이전트 (OpenAI Codex, 2026-12-24): `review-result-2.md`.
  판정 요약: 두 최종 진술과 수치 변환(367/386 ↔ 366/385)은 정확.
  전체 판정은 공개 보류 — 의존 소스 누락으로 공리·정의 동일성을
  독립 검증할 수 없고, 신규성 외부 사이트 접근이 제한됐기 때문이다.
- 대조 결과: 두 검증 모두 정리 진술과 수치 변환이 정확하다고 했다.
  둘 다 의존 소스 누락을 핵심 문제로 지적했고, 이는 이 공개 레포에
  폐포 2,201개 모듈·vendor·scripts 전체를 올려 해소했다. 따라서
  이제 누구나 소스를 받아 재빌드·공리 확인을 독립적으로 재검증할 수
  있다. 신규성은 두 검증 모두 "검색에서 기록을 찾지 못함" 수준이며,
  검색 부재가 선행 기록 부재의 증명은 아니다.

- 3번 에이전트 (Claude Code 재검증, 2026-12-24): `review-result-3.md`.
  판정 요약: 의존 소스 완비(폐포 2,201 + vendor, 빠진 모듈 0),
  `sorry`/`admit`/`native_decide`/새 `axiom` grep 통과,
  `thresholds` 정의가 Formal Conjectures와 글자 단위 일치.
  `#print axioms` 직접 실행은 전체 빌드가 필요해 확인 불가.
- 4번 에이전트 (OpenAI Codex, 2026-12-24): `review-result-4.md`.
  판정 요약: 소스 검색(grep) 통과. 전체 소스로 빌드한 두 최종 정리의
  공리 목록은 확인 불가(전체 빌드 공리 출력 미확보).
- 최종 대조: 검증 1·2번의 핵심 지적(의존 소스 누락)은 공개 레포
  업로드로 해소됐고, 3·4번이 소스 완비와 grep 통과를 독립 확인했다.
  정리 진술·수치 변환·`thresholds` 정의 일치는 확인됐다. 남은 것은
  `#print axioms` 실행의 독립 재현뿐이며, 이는 전체 빌드(수 시간)가
  필요하다. 작성자 측 공리 출력 기록은 `axioms.txt`에 구분해 남겼다.
  따라서 현 상태의 고지는 "공리 출력은 작성자 기록이며 독립
  재현되지 않음"이다.
