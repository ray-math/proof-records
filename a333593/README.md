# Bala's two-parameter supercongruence: the negative-B slice

**Author:** Hoechang Ray Kim
**Date:** 2026-12-30

**Result.** For integers $1\le A<b$, a prime $p\ge5$, and all $m,r\ge1$, the
truncated sums
$$S_{A,b}(n)=\sum_{k=0}^{An}\binom{bn}{k}^2,\qquad
T_{A,b}(n)=\sum_{k=0}^{An}(-1)^{n+k}\binom{bn}{k}^2$$
satisfy
$$S_{A,b}(mp^r)\equiv S_{A,b}(mp^{r-1}),\qquad
T_{A,b}(mp^r)\equiv T_{A,b}(mp^{r-1})\pmod{p^{3r}}.$$
These are the $B=-b<0$, $A<b$ cases of Peter Bala's two-parameter
supercongruence conjecture on OEIS A333592/A333593, since
$\binom{-bn+k-1}{k}=(-1)^k\binom{bn}{k}$. The case $B>0$ was proved in an
alphaXiv preprint of 2026-12-09, which explicitly leaves $B<0$ aside.

**Novelty level.** No prior proof of this slice was found (OEIS entries and
comments, Left to Solve item pages — A333593 has no item, A333592 covers only
$A=B=1$ — GitHub code search, arXiv, Zenodo, SSRN, Formal Conjectures,
Palomar, and the framing literature on truncated hypergeometric
supercongruences). This is a "not found" statement, not a priority claim.

**Verification.** Human (paper) proof in `proof.md`, adversarially reviewed;
numerical checks in `verify.py`. No Lean formalization.
