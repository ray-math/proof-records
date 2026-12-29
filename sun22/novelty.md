# Sun Conjecture 22 (2.23) for General Odd n — Novelty Gate Verdict

Date checked: 2026-12-29

Claim in question: for a prime $p>5$, odd $n$,
$F(n)=\sum_{k\le (n-1)/2}(42k+5)\binom{2k}{k}^3/4096^k$,
$C_n=\binom{n-1}{(n-1)/2}16^{-(n-1)/2}$, $\varepsilon=(-1)^{(p-1)/2}$,
$$\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}\equiv -\frac34\varepsilon\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}.$$

## Verdict

**Li–Wang does not imply the general odd $n$ case. There is no reason to stop.**
Within the scope searched, general odd $n$ remains open and the novelty stands.
However, there is active competition for priority in the same family (the Fong pipeline).

## Close Reading of Li–Wang, arXiv:2612.20892

Song-Xiao Li, Su-Dan Wang, *q-Analogues of Van Hamme's (K.2)
supercongruence and its refinement*, arXiv:2612.20892v1 (submitted 2026-12-13,
only v1 existed as of the date checked).

- **Theorem 1.1**: for odd $n$, a $q$-analogue of the half sum holds
  modulo $[n]\Phi_n(q)^3$. The right-hand side is a single-scale approximation,
  $[n]$ with a correction in powers of $(1-q)$ attached.
- **Theorem 1.3**: a $q$-analogue of the same modulus for the full sum
  (full sum, $k\le n-1$), including an extra term. A $q$-analogue of Sun's
  Euler-number refinement (1.3).
- **Corollaries 1.2 / 1.4**: only the specialization $n=p^r$, $q\to1$.
  E.g. $F(p^r)\equiv 5p^r(-1)^{(p^r-1)/2}\pmod{p^{r+3}}$.
- **§5**: presents Conjecture 5.1 (the $p^r$ version of the Euler refinement),
  5.2 (Swisher (K.3): $F(p^r)\equiv\varepsilon pF(p^{r-1})\pmod{p^{4r}}$), and
  5.3 (Dwork type for the full sum) **as open conjectures**.

### Why It Does Not Imply the Claim

1. **There is no comparison formula.** Both theorems are only approximations
   of the single-scale $F(N)$; the comparison $F(pn)-\varepsilon pF(n)$, the
   normalization $C_n^3$, and the coefficient $\mathcal H_{p-1}/p^2$ appear
   nowhere.
2. **The modulus collapses as $q\to1$.** $[N]\Phi_N(q)^3$ becomes
   $N\Phi_N(1)^3$ at $q=1$, where $\Phi_N(1)=p$ ($N=p^r$) and
   $\Phi_N(1)=1$ if $N$ has two or more distinct prime factors. Hence if $n$
   has a prime factor other than $p$, one obtains $F(pn)$ only $\bmod pn$.
   The leading term $5pn$ cancels the leading term of $\varepsilon pF(n)$,
   but the error remains $O(pn)$, far short of the precision
   $(pn)^4C_n^3p^2$ and the determination of the coefficient that the claim
   requires. Even in the case $n=p^{r-1}$, the Corollary gives the difference
   only $\bmod p^{r+3}$, far from the required $p^{4r}$ level.
3. **The authors themselves left a weaker case as a conjecture.** The case
   $n=p^{r-1}$ of Sun (2.23) is stronger than (K.3), so if the Li–Wang
   theorems implied (2.23), Conjecture 5.2 could not have been presented as
   open in §5 of the same paper. (This argument does not rule out the
   possibility that the authors missed an implication, but the modulus
   computation in 1–2 above shows there is no direct specialization path.)
4. That said, the $q$-WZ pair (2.1) in §2 is powerful as a tool: the
   isitsolved note obtains from its $q=1$ case the exact identity
   $F(n)=nC_n^3(2T_n-3)$ and proved the case $n=p^{r-1}$. This is additional
   work, not an implication of the theorems, and it did not reach general $n$.

## Novelty Recheck Immediately Before Starting (2026-12-29)

- **isitsolved iis:2612.01590** (*A proof of Swisher's (K.3)
  supercongruence*): Version 2 (2026-12) confirmed as the latest (no v3).
  It proves the case $n=p^{r-1}$ up to $\bmod p^2$ and states explicitly in
  the abstract and introduction that "general odd $n$ remains open" and that
  $n=1$ is due to Hu.
- **Fong Zenodo (2026-12-20)**, DOI 10.5281/zenodo.25424137:
  (K.3) only, i.e. the half-sum case $n=p^{r-1}$. Includes Lean verification.
- **Fong follow-up Zenodo (2026-12-27)**, DOI 10.5281/zenodo.25672163:
  Li–Wang Conjecture 5.3, i.e. a proof of the Dwork type $\bmod p^{3r+1}$
  for the **full sum** $S(p^r)$. It is neither the half sum nor general $n$,
  so it is unrelated to (2.23).
- For the paired series $(21k+8)\binom{2k}{k}^3$ full sum there is a result
  for general multiples $m$, but the series and the summation range differ,
  so it is separate from the present claim.
- Searches of the kind "Sun Conjecture 22 (2.23) general odd n proof" found
  no proof for general $n$ other than the isitsolved note above.

## Conclusion

- Does it imply the claim: **No** → the immediate-stop verdict does not apply.
- Novelty: general odd $n$ (2.23) appears to be open as of the date checked,
  and work may begin.
- Risk: the Fong pipeline produced results in the same family in quick
  succession on 12-20 and 12-27, so competition for priority is real. If work
  begins, speed comes first.
