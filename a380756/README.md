# A380756 — 자기역원·경계 공식

탐욕 순열 a(n) (gcd(m,n)=1이고 이진 전개 0의 개수가 같은 가장 작은 미사용 m)에 대해 a(a(n))=n과 경계 공식 a(2^k)=2^(k+1)+1, a(2^k+1)=2^(k-1) (k>1)을 증명했다.

- 수준: 종이 증명 + 수치 검증. Lean 없음.
- 신규성: "증명을 못 찾음" 수준이다 (novelty.md 참조). 순열성 자체는 선행 결과(Left to Solve Lean 증명 수용)라 주장하지 않는다.
- 파일: proof.md (증명), novelty.md (신규성 확인 기록), verify.md (적대적 검증), verify.py (수치 검증).

저자: Hoechang Ray Kim, 2026-12-29.
