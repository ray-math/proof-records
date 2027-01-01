# Novelty check (2027-01-01)

Statement: infinitely many extremal abelian-square-free words over four
letters (Ter-Saakov–Zhang, Conjecture 4.2, arXiv:2009.10186; shortest
example `abcdbacbdcba`).

Classification: apparently open before this record; novelty is at the
"no prior proof found" level.

Places checked, with results:

- Original paper arXiv:2009.10186 read directly: definition, shortest
  example, Conjecture 4.2 stated without proof.
- Citing literature: Grytczuk–Kordulewski (J. Integer Sequences 24,
  2021; arXiv:2104.04841) cite it as a conjecture. Hong–Zhang
  (arXiv:2107.13123) is about ordinary squares, not abelian squares.
  Web searches for the conjecture label and exact phrases found no
  solution claim.
- Left to Solve: no item (`arxiv-2009.10186` returns 404; site search
  finds only the unrelated binary-word entry oeis-a268084).
- Formal Conjectures: code/issue search for "abelian square",
  "Ter-Saakov", `abcdbacbdcba`, `2009.10186` — only Erdős 231/192 and a
  binary-word entry; nothing on extremal words.
- Palomar registry API: queries `abelian square extremal`,
  `Ter-Saakov`, `abcdbacbdcba` — 0 entries.
- OEIS: sibling entries A002842 and A194923 read directly; no extremal
  infinitude claim in comments.
- arXiv / Zenodo / SSRN / isitsolved: no linear solution found. One
  relevant Zenodo record, 10.5281/zenodo.23930689 (2026-11-03,
  unreviewed), claims insertion rigidity for *circular*
  abelian-square-free words built from the Keränen substitutions
  (lengths 85, 102, 105, 107, 109): any insertion into a circular image
  concatenation creates an abelian square of length at most 28. Scope
  comparison: that is the circular analogue. Linearizing leaves the
  insertions within 27 positions of either end uncertified, since the
  witnessing square may wrap the cut. It therefore does not settle the
  linear conjecture. The present record re-verifies the internal
  rigidity for the 85-morphism independently (witness length at most
  14) and adds boundary caps plus a crossing-square exclusion.
- Exact strings `abcdbacbdcba` and `123421324321`: only the original
  paper and the 2021 citing paper.
- Framing literature: Zimin words and Korn/Bullock maximal (ends-only)
  abelian-square-free words use a weaker notion and do not imply the
  result. Mol–Rampersad (arXiv:2001.11763) treat extremal ordinary
  square-free ternary words.
