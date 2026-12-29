# 5-dimensional free admissible lattices — closing the completeness gap

Hoechang Ray Kim, 2026-12-29.

Wang–Xiang–Zhang (arXiv:2612.28385v1) classify 85 types of 5-dimensional
free admissible lattices, but their argument uses an unjustified bound
[Λ:L] ≤ 41. We show the conclusion survives without that bound: there is
no 5-dimensional free admissible lattice of index ≥ 42. Hence, assuming
the correctness of their Case 1 list (83 types), the list of 85 types is
complete. We also point out a defect in the admissibility test as written
in their §5 (it misses the case x = p/a5); the final count appears
unaffected, but the argument as written needs repair at that point too.

- Level: paper argument (bound recomputation + gap structure, reusing the
  paper's framework) + C++ computational certificate (`enum.cpp`, exact
  integer arithmetic). No Lean.
- Novelty: at the level of "no record found of the gap being closed"
  (see novelty.md). This is not a claim that the gap was known to be open.
- Cited prerequisites (not reproved here): completeness of the
  4-dimensional classification, correctness of the Case 1 list of 83 types,
  and Bantegnie's p*_5 = 41. The new content is only the absence of
  lattices of index ≥ 42.
- Files: proof.md (argument), novelty.md (novelty check record),
  verify.md (adversarial verification), enum.cpp (enumeration certificate).
