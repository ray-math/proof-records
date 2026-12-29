# Liu Conjecture 6.1 신규성 확인 (2026-12-29)

## 결론

- **Conjecture 6.1 전체는 신규 아님.** F 가지는 이미 완전 해결 주장이 있다.
- **남은 후보는 B 가지의 모든 n 증명뿐.** 아래 출처들에서 B 전체 증명은 못 찾았다.
- 단, 경쟁자가 이미 추적 중이다(아래 atlas). 선점 경쟁 있음.

원문: Ji-Cai Liu, arXiv:2403.19503v2, Conjecture 6.1 — p≥5, 수열 B·F,
u_np ≡ u_n + (1/2)p²(p/3)B_{p−2}(1/3)·U_n (mod p³), U_n은 p 무관 정수열.
B의 U 시작값 3, 36, 243, 1008, … / F의 U 시작값 10, 240, 3780, …
https://arxiv.org/html/2403.19503v2/

## F 가지: 이미 해결 (중요)

GitHub `sapinedamo/supercongruences-atlas`(Hexagon δζ 논문 저자 Pineda Montoya의
우선권 카탈로그, 2026-12-26~28 갱신) AT-008 = Liu 6.1-F:
"Public full-proof claim", Guo-Shuai Mao (2023-12),
doi:10.13140/RG.2.2.23378.73922 (ResearchGate 프리프린트).
F_n=(−1)^n Q_n 대입으로 U_n=10n²F_{n−1} (초기값 10, 240, 3780 일치).
즉 F의 Bernoulli 계수는 이미 명시·증명 주장됨. 새로 주장하면 안 됨.
(주의: Mao 원문 자체는 직접 열람 못 함 — atlas의 판정을 인용한 것.
착수 전 RG 원문 확인 권장.)

## B 가지: 부분 결과만

같은 atlas AT-007 = Liu 6.1-B: "Public partial proof" 1건.
Guo-Shuai Mao, Chen Zhang (2023-05), doi:10.13140/RG.2.2.23176.19205/1 —
n=1,2,3만 (Sun의 원래 경우). 모든 n 증명 주장 없음.
atlas review_230.csv도 "A few initial values do not establish the all-n statement."

## 출처별 조회 결과

### Formal Conjectures (google-deepmind/formal-conjectures) 내부
GitHub 코드검색 (2026-12-29):
- `"2403.19503" repo:…` 0건, `"Ji-Cai Liu" repo:…` 0건, 이슈검색 arXiv 번호 0건.
- `Apery` 3건·`supercongruence` 8건은 OEIS/Wikipedia 항목으로 무관.
→ 이 추측 자체가 저장소에 없음 (형식화도, 해결 표시도 없음).

### Palomar 직접 조회
공식 데이터 API `data.palomar-registry.org/api/v1/results` (revision 4680):
q="Liu Apery Bernoulli supercongruence", "supercongruence Bernoulli",
"Ji-Cai Liu", "Apery-like Bernoulli" 모두 entries=[].
→ Lean 등록 증명 없음.

### Zenodo / SSRN
- Zenodo: site 검색 `"Ji-Cai Liu" supercongruence`, `"2403.19503"` 관련 B·F 증명 없음.
  관련 기록은 Blanco Gómez의 δ 등 7개 수열 프리프린트(doi:10.5281/zenodo.24071393 등)와
  Hexagon 보충자료뿐. (Zenodo API 직접 조회는 403 차단 — 이 경로는 미확인으로 남음.)
- SSRN: site 검색 `"Ji-Cai Liu"`, `"2403.19503"`, supercongruence Bernoulli 모두 해당 없음.

### GitHub 전체
- `"Liu Conjecture 6.1"` 코드검색 0건. `"2403.19503"` 26건은 대부분 위 atlas와 RSS 수집.
- `farilyaz/MathProofs`: B·F 포함 15개 sporadic 수열의 보간(interpolation) 초안 있음.
  단 repo 내 `Bernoulli` 검색 0건 — Bernoulli 계수 공식 증명이 아님 (다른 명제).
- Blanco Gómez 7개 수열(Franel, Apéry, Domb, δ, ε, C, E)에 B·F 없음.

### 자매 Hexagon δζ 해결 주장 — B·F 포함 여부: 포함 안 함
- Hexagon 2612.08028 "The Two All-n Branches of Liu's Conjecture 6.2" (2026-12-26):
  δ·ζ만, mod p⁴, B_{p−3} 계수. B·F 언급 없음. https://hexagonmath.org/2612.08028
- Hexagon 2612.08950v1 "Liu's Two Supercongruences…" (2026-12-27):
  δ·ζ만. B·F 없음. https://hexagonmath.org/2612.08950v1
- Hexagon에서 "Liu's Conjecture 6.1" 검색해도 B·F 논문 없음.

## 판정

- 신규성 있는 목표: **B 가지 모든 n, 계수 U_n 명시** 하나뿐.
- F는 Mao 2023 선행, δζ는 Hexagon 2026-12 선행 주장 — 둘 다 제외.
- 경쟁 신호: atlas 저자들이 AT-007을 partial로 추적 중이고 12-26에 검색 기록까지 남김.
  B를 노리는 사람이 이미 있을 수 있음. 착수하면 속도 중요.
- 남은 빈틈: Mao RG 원문 2건 직접 확인, Zenodo API(403) 재확인.
