# A067787 신규성 재확인 (2026-12-29, 착수 전 + 최종)

진술: pi(sigma(n)) = phi(n)인 n은 3, 9, 34, 190, 224, 606, 680, 4128, 6996, 8928뿐이다.
OEIS 항목에 완전성 conjecture 문장은 없다. "추측 해결"이 아니라 목록 완전성 증명으로만 말한다.

확인한 곳:
- OEIS A067787 본문·댓글 직접 확인: 항 10개, 10^6까지 없음(Israel 2017-05-17),
  10^9까지 없음(Irvine 2024-01-05), 키워드 nonn,more, 완전성 주장 없음.
  https://oeis.org/A067787
- OEIS internal 직접 확인: 최신 개정 #15, 2024-01-05. https://oeis.org/A067787/internal
  단, 전체 편집 이력 페이지는 열지 못함(gap). internal에 보이는 최신 개정까지만 확인.
- Left to Solve: https://lefttosolve.com/p/oeis-a067787 직접 접근 404,
  site 검색도 결과 없음. 항목 없음으로 보이나 비공개·미색인 작업은 배제 못 함.
- 자매 A067786 (phi(n)=2pi(n)): Left to Solve에서 2026-11-28 Lean 증명 수용,
  시도자 최소 3명. 방법 전이 가능해 선점 위험 높음.
  https://lefttosolve.com/p/oeis-a067786
- 자매 A067788 (sigma(n)-phi(n)=pi(n)): 항이 2.0e12까지 이어져 같은 유한 목록 패턴 아님.
  https://oeis.org/A067788/internal
- GitHub 직접 코드·이슈 검색: 이슈 0건, google-deepmind/formal-conjectures 내 0건.
  일반 코드 히트 중 관련은 jOEIS 구현뿐. Formal Conjectures는 저장소 코드 검색까지 확인.
- arXiv/Zenodo/SSRN/Palomar: "A067787"·진술 키워드 site 검색에서 관련 증명 없음.
  단, 각 사이트 내부 검색을 직접 실행한 것은 아니므로 gap. Palomar 레지스트리 내부 조회도 못 함.
- framing 문헌: Dusart/Axler/Broadbent 명시적 pi·theta bound는 재료일 뿐,
  일반 정리가 이 목록 완전성을 특수경우로 포함하지 않음.

분류: apparently open (증명을 못 찾음). 미해결 확정 아님.
