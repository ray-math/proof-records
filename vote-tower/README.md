# Ballot-number odd-power tower: integrality and supercongruence for all odd r ≥ 3

Hoechang Ray Kim, 2026-12-30.

**Result.** For every odd $r\ge3$, $c_r(N)=S_r(N)/\binom{2N-1}{N-1}$,
where $S_r(N)=\sum_{k=0}^{N-1}\bigl(\binom{2N-1}{k}-\binom{2N-1}{k-1}\bigr)^r$,
is an integer and satisfies $c_r(np^t)\equiv c_r(np^{t-1})\pmod{p^{3t}}$
for every prime $p\ge5$ and all $n,t\ge1$ — one uniform proof for all
odd $r\ge3$, with odd $r\ge9$ the new slice.

The cases $r=3,5,7$ are prior work and are not claimed here:
$r=3$ (PRs #10575/#68663), $r=5$ (PR #50874, Medrov,
`proofs/oeis-a361889.lean` in `lefttosolve2/open-math-agents`), and
$r=7$ (PR #51115). The proof uniformizes the $r=5$ block-decomposition
argument, reusing its $r$-independent material (weighted reflection
divisibility, unit-factorial approximation, central binomial scaling,
and the `upper_lower_scale` scaling lemma) and rewriting the
exponent-dependent steps for general odd $r$.

## Files

- `proof.md` — full proof: statement, reused inputs (A)–(D),
  integrality, correction-term decomposition, block shell
  congruences, and moment assembly.

## Novelty and verification

Novelty is at the level of "no proof found": no proof for general odd
$r$ (in particular odd $r\ge9$) was found in the sources checked on
2026-12-30 (OEIS, Left to Solve search, GitHub, Zenodo, SSRN, arXiv,
Hexagon, aiXiv, Figshare, alphaXiv). An unindexed prior proof may
exist; this is not a priority claim.

Verification: paper proof, checked adversarially against the $r=5$
source file, plus exact-integer numerical checks (tower congruence
for $r=9,11$, $p=5,7$; decomposition, shell, and moment identities in
small ranges). No Lean formalization.
