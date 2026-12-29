# A051709 신규성 재확인 (2026-12-29)

주장: f(n) = σ(n) + φ(n) − 2n = k, k ≥ 3 고정 시 해는 유한. 보너스 상한 n ≤ (k−1)^3.

## 결론 먼저

- **기존 증명을 못 찾았다.** 유한성도, n ≤ (k−1)^3 상한도 명시한 기록을 못 찾았다.
- OEIS 원문은 지금도 "It seems"(추측 어조)로 남아 있다. 즉 공개 기록상으로는 아직 안 풀린 상태로 보인다.
- 단, "없다"가 아니라 "못 찾았다"이다. 증명이 짧아서 어딘가(교재 연습문제 풀이, 포럼 답글 등)에 조용히 있을 위험이 크다.
- 신규성 가치는 약~중간. 아래 Helenius 점화식(2015)과 Firoozbakht 항등식(2015)이 있으면 유한성은 거의 자명한 따름정리 수준이라, 주장할 수 있는 건 "명시적 진술·증명·상한을 처음 찾았다"까지다. 큰 새 정리로 말하면 안 된다.
- D3 추정(신규성 포함 성공 ~50%)은 그대로 유지. 음성 검색 결과만으로 올리지 않는다.

## 확인 목록

### 1. OEIS 원문 A051709
- https://oeis.org/A051709/internal — revision #58, 2023-12-03 직접 열람.
- T. D. Noe (2002-08-01): a(n)=0 ⟺ n=1 또는 소수, a(n)=2 ⟺ 서로 다른 두 소수의 곱.
- Jianing Song (2021-06-27): a(n)=1 ⟺ n=p^2, 그리고 "It seems that a(n) = k has only finitely many solutions for k >= 3." — 증명 아닌 관찰 어조.
- 링크는 b-file과 Rivera Puzzle 76뿐. 유한성 증명 링크 없음. (k−1)^3 상한 없음.
- 판정: OEIS 자체가 아직 미해결로 취급.

### 2. Rivera Puzzle 76
- http://www.primepuzzles.net/puzzles/puzz_076.htm — 전체 직접 열람. Jud McCranie·Carlos Rivera, 1999-11.
- 기록: z(p)=0, z(p^2)=1, z(pq)=2, z(p^3)=p+1, z(p^4)=p(p+1)+1, z(p^k)=1+p+…+p^(k−2), z(pqr)=2(p+q+r), 완전수 관찰, Subbarao 합동식.
- Chris Nash (1999-12-20): 뫼비우스 반전으로 z(n) ≥ 0, 등호는 n=1·소수뿐임을 증명.
- Farideh Firoozbakht (2015-01): f(n) = Σ_{d|n, 1<d<n} (d − φ(d)) 항등식, 합성수에서 >0. Jordan totient 일반화 J_k(n)+σ_k(n) > 2n^k도 언급.
- **k ≥ 3 유한성·(k−1)^3 상한 없음.** 단 Firoozbakht 항등식은 유한성을 쉽게 보이게 만드는 재료다 (본인은 진술 안 함).

### 3. math-fun / Helenius (2015)
- https://mailman.xmission.com/hyperkitty/list/mathfun@mailman.xmission.com/message/SXQVDDREZXQTVD27D4JJZMBXGV4GHR3L/
- David Wilson 질문 (2015-11-20): φ(n)+σ(n)−2n ≥ 0인가, =5인 n이 있는가.
- Fred W. Helenius 답변: Niven–Zuckerman–Montgomery 연습문제 4.2.21임을 지적하고,
  - p∤n이면 f(pn) = p·f(n) + σ(n) − φ(n) ≥ p·f(n)
  - p|n이면 f(pn) ≥ p·f(n) + 1
  로 f(n)=0 분류와 f(n)≠5를 증명. f(p^2)=1, f(2^k)=2^(k−1)−1 등도 기록.
- **일반 k ≥ 3 유한성·상한은 진술 안 함.** 그러나 이 점화식이 가장 가까운 선행 메커니즘이다. 유한성은 이걸로 거의 바로 따라온다. 쓸 때는 반드시 인용할 것.

### 4. 교재·올림피아드·문제집
- Niven, Zuckerman & Montgomery, *An Introduction to the Theory of Numbers* 5판 연습문제 4.2.21: φ(n)+σ(n) ≥ 2n (등호 분류 포함). https://solverer.com/solutions/ivan-niven/an-introduction-to-the-theory-of-numbers/exercise-4-2-21::160
- Kvant 문제 967 (V. F. Lev): σ(n)+φ(n) ≥ 2n 증명. https://brain-kvant.pages.dev/math/967/
- John Voight MATH 255 과제 (2009-03-18) 7.2.25*: φ(n)+σ(n)=2n인 n 전부 찾기. https://jvoight.github.io/Sp2009-255/255-HW07.pdf
- Sándor–Atanassov 부등식 문헌: φ(n)+σ(n) ≥ 2n 수준까지만. https://ar5iv.labs.arxiv.org/html/2404.17165
- 일부 문제집이 이 부등식을 IMO Short List 1983 (Belgium) 귀속으로 적으나 원본 대조는 못 했다. 귀속은 미확인으로 취급.
- **어느 것도 k ≥ 3 유한성·상한 없음.** 단 교재 전수 검사는 아니고 웹 검색 기반이다.

### 5. MathOverflow / Math StackExchange
- 식·유한성·=k·=5 관련 검색 다수 수행. 일반 유한성이나 상한을 진술·증명한 글 못 찾음.
- 알려진 MSE 글은 k=0·부등식 수준: 1215261 (φ(n)+σ(n)=2n인 n 찾기), 2888880 (φ(n)+σ(n) ≥ 2n인가).
- MO 318749: 점화 a_{n+1} = φ(a_n)+σ(a_n)−a_n 의 유계성 문제. 부등식과 등호 분류만 사용, 고정 k 유한성과 무관.
- MO의 Iannucci 식 관련 글(user142929, 마지막 활동 2019-09-27)은 다른 식. https://math.llm-reading.com/en/open-problems/mo-342609
- 한계: MSE 본문 직접 열람이 정책상 막혀 검색 결과·간접 인용으로만 확인했다.

### 6. arXiv / Zenodo / SSRN
- site:arxiv.org A051709 및 식 검색: 해당 없음.
- site:zenodo.org A051709 및 식 검색: 해당 없음. (Zenodo 내부 직접 검색은 안 했고 검색엔진 기반.)
- SSRN: 무관한 결과만.
- "sigma(n)+phi(n)=2n+k" 정확 검색: 해당 기록 없음. 나오는 건 Iannucci σ(n)=n+φ(n), φ(n)=φ(n+k) 등 다른 문제.
- 가까운 문헌: Douglas E. Iannucci, "On the Equation σ(n) = n + φ(n)", *Journal of Integer Sequences* 20 (2017). 다른 식이고, σ(n)+φ(n)=2n 분류를 포럼 수준 기지 사실로 언급만 함. https://cs.uwaterloo.ca/journals/JIS/VOL20/Iannucci/ian5.html

### 7. GitHub / Left to Solve / Formal Conjectures 등
- site:github.com A051709: 결과 없음. 일반 검색에서는 sequence-machine의 Lean 정의·데이터 코드만 (예: A344996 정의에 A051709 사용). 유한성 증명 없음. https://raw.githubusercontent.com/jonmaiga/sequence-machine-data/main/lean/Seq/B004/C004.lean
- 한계: GitHub 코드 검색 자체는 로그인 제한으로 직접 못 돌렸고 웹 색인 기반이다.
- Left to Solve: A051709 항목 없음 (site 검색 무결과, D3 확인과 일치). Formal Conjectures·Palomar·Hexagon·isitsolved 등록도 못 찾음.

### 8. OEIS 자매 항목
- A065387 (σ(n)+φ(n)): k=0,1,2 분류와 Atanassov 하한까지. 유한성 없음.
- A278373 (A051709의 치역): f(pqr)=2(p+q+r) 언급. 유한성 없음. https://oeis.org/A278373
- A278374 (치역값별 최소 n): 계산표만. https://oeis.org/A278374
- A001248 (소수 제곱): Song 코멘트가 a(n)=1 경우로 연결.
- A002808 (합성수): σ(n)+φ(n) > 2n ⟺ 합성수, Firoozbakht/Rivera 인용.
- A344753 (σ(n)+ψ(n)−2n, Dedekind ψ 유사형): 유한성 주장 없음. https://oeis.org/A344753/internal
- A345001 (A003415 유사형): 해당 주장 없음.

### 9. Framing — 주장을 흡수할 일반 정리
직접 흡수하는 일반 정리는 못 찾았다. 가까운 것들:

1. **Helenius 점화식 (2015)** — 위 3번. 유한성을 따름정리로 만드는 핵심 재료. 가장 큰 신규성 할인 요인.
2. **Firoozbakht 약수합 항등식 (2015)** — 위 2번. 역시 유한성을 쉽게 보이게 함. 본인 진술은 없음.
3. **Pebody 정리 (A112730)**: σ(m)−φ(m)=n, n>2이면 m ≤ (n−1)^2/4. 다른 함수(σ−φ)라 직접 함의는 안 하지만, 같은 기여자 집단이 비슷한 유한성·상한 문제를 명시적으로 풀어 기록했다는 뜻이다. A051709 쪽이 비어 있는 게 의미 있으면서도, 동시에 "쉬운 건 이미 누가 했을 수 있다"는 경고이기도 하다. https://oeis.org/A112730/internal / Rivera: https://www.primepuzzles.net/puzzles/puzz_343.htm
   - Left to Solve가 2026-11-29 A112730을 기지 결과로 Lean 형식화함: https://lefttosolve.com/p/oeis-a112730
4. **Makowski / Jordan totient 부등식**: n^k·τ(n) ≥ J_k(n)+σ_k(n) ≥ 2n^k. 부등식 일반화일 뿐 고정값 유한성 아님. http://inf.ucv.ro/~ami/index.php/ami/article/viewFile/395/359
5. **Sándor–Atanassov**: 부등식까지만.
6. **Aliquot − cototient 재작성** f(n)=(σ(n)−n)−(n−φ(n)): Luca–Pomerance 합성·독립성 연구만 나오고 고정 차이 유한성은 없음. https://math.dartmouth.edu/~carlp/alicot3.pdf
7. **Iannucci 식** σ(n)=n+φ(n): 다른 문제, 훨씬 어려움.
8. **(k−1)^3 상한**: 정확 검색 포함해 어떤 기록도 못 찾음.

## 남은 미확인 (정직하게)

- GitHub 코드 검색 직접 실행 못 함 (웹 색인만).
- MSE 본문 직접 열람 못 함 (검색·간접 인용만).
- 교재 전수 검사 아님 (웹 검색 기반). 연습문제 풀이집 어딘가에 있을 가능성 배제 못 함.
- Zenodo 내부 직접 검색 안 함.

## 권장 주장 문구

- 가능: "k ≥ 3 유한성과 n ≤ (k−1)^3 상한의 명시적 증명을 기존 기록에서 찾지 못했다. OEIS A051709는 2021년 Song 코멘트 이후에도 추측 어조로 남아 있다."
- 불가: "최초 증명", "새 정리" 같은 단정. Helenius(2015)·Firoozbakht(2015) 재료 인용 필수.
- 성과 크기: OEIS 코멘트 하나 해소 + 명시 상한. 짧은 proof-records 노트 / OEIS 코멘트 수준.
