# Novelty check for A357963

Checked 30 December 2026. Classification: **apparently open; no earlier
proof found**. This is a statement about the search, not a priority
claim.

Places checked:

- OEIS A357963 (internal, rev. #17, 3 July 2025): the permutation and
  prime-order statement is still listed as a conjecture; comments and
  links contain no proof. Cross-references: A001221, A064413, A352187,
  A336957, A357942, A357992, A357994, A358267.
- OEIS edit history for A357963, read directly: editing diffs only, no
  record of a proof or resolution.
- Left to Solve: the item page for A357963 returns 404 (no item), read
  directly. In the `lefttosolve2/open-math-agents` repository there is
  no `proofs/oeis-a357963.lean`, `statements/oeis-a357963.lean`, or
  `reductions/oeis-a357963.R1.lean`; GitHub code search for
  `oeis-a357963` returns nothing.
- Sibling A357992 (selector based on $a(n-2)$, a different rule): Left
  to Solve agent brief read directly, status "proof accepted, statement
  being verified" (Lean proof, PR #279661; review issue #341779 records
  the same two properties for that rule). It does not cover A357963.
  A note in `globalskymail-ctrl/oeis-proofs` (1 December 2026) proves
  only an equivalence for A357992; that repository's
  `proofs/A350000-A359999/` folder was listed directly and contains no
  `A357963.pdf`.
- Sibling A357994 (maximum instead of minimum selector): Left to Solve
  item read directly; still open, at least 10 attempts, reduction with
  the prime-order part proved and odd prime powers open. The maximum
  rule is different and the present argument does not transfer to it.
- Sibling A358267: Left to Solve agent brief read directly, status
  "proof accepted, statement being verified" (PR #105871), under a
  different rule; does not cover A357963.
- Siblings A352187 and A357942, read directly: A352187 (a gcd-based
  rule) still lists its conjectures as open; A357942 (product of new
  prime factors) has no conjecture statement or proof. Neither covers
  A357963.
- EKG sequence A064413: the Lagarias–Rains–Sloane theorem concerns the
  $\gcd>1$ rule, not this selector rule. A336957 (Enots Wolley) is a
  different rule.
- GitHub and web search for `A357963`: only the OEIS entry and hash
  noise; no proof found. Searches restricted to Lean/Markdown/PDF
  extensions likewise found nothing relevant.
- arXiv: search for `A357963` found nothing relevant.
- Zenodo: search for `A357963` and EKG-related terms found no relevant
  record.
- SSRN: site-restricted web searches found nothing relevant. Direct
  access to the SSRN search page failed with a network error on
  30 December 2026, so the on-site search itself remains a disclosed
  gap.
- Formal Conjectures: code search in
  `google-deepmind/formal-conjectures` for `A357963` returns nothing.
- Palomar: direct API query `q=A357963` (and `q=Sycamore`) returns an
  empty entry list; `q=357963` returns one unrelated MathOverflow
  entry.
- Framing literature: the EKG theorem, the Yellowstone-family results,
  and the accepted sibling proofs above all use different rules; no
  general theorem containing A357963 as a special case was found.

Remaining gaps: the SSRN on-site search (network failure, above), the
possibility of a mention inside another folder's PDF in the
`globalskymail-ctrl/oeis-proofs` repository (its code search reports
incomplete results), and unindexed proofs that code search cannot see.
The proof is short, which raises the chance of an undiscovered earlier
proof; the novelty level is therefore stated only as "no proof found".
