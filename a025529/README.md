# OEIS A025529: a composite cube dividing a(n-1), refuting the related observation

Hoechang Ray Kim, 2026-12-31.

## Result

Let $a(n)=H_n\operatorname{lcm}(1,\dots,n)$, where
$H_n=1+\frac12+\dots+\frac1n$ (OEIS A025529). The entry records
the observation that the composite $n$ with $n\mid a(n-1)$ seem
to be only the squares $n=p^2$ of primes $p>3$. This is false:
for $p=16843$ and $n=p^3=4778134229107$, one has $n\mid a(n-1)$,
although $n$ is composite and not a prime square. More
precisely, for every prime $p>3$,
$$
p^3\mid a(p^3-1)\quad\Longleftrightarrow\quad
v_p(H_{p-1})\ge 3,
$$
and $p=16843$ satisfies the right-hand condition. The main
conjecture in the entry (that $n^2\mid a(n-1)$ with $n>3$ forces
$n$ prime) is not touched by this counterexample and remains
open; see `note.md`.

## Novelty level

Moderate as a correction, small as mathematics: the proof is a
short $p$-adic grouping argument, and the only computation is
verifying $v_p(H_{p-1})\ge3$ for the explicit prime $p=16843$.
The point is that the recorded observation overlooks exactly
the primes with $v_p(H_{p-1})\ge3$, whose existence the same
entry notes in a neighbouring comment. No prior statement of
this counterexample was found in the sources checked below.

## Verification method

- Analytic proof in `note.md`: grouping the terms of
  $a(p^3-1)=\sum_{k<p^3}L/k$ by $v_p(k)$, where
  $L=\operatorname{lcm}(1,\dots,p^3-1)$, and pairing $u$ with
  $p^r-u$ in the unit sums.
- `certificate.py`: trial-division primality of $16843$;
  $\sum_{u=1}^{p-1}u^{-1}\equiv0\pmod{p^3}$ by modular inverses
  (and nonzero modulo $p^4$, so $v_p(H_{p-1})=3$ exactly);
  exact small-case instance checks for small primes at $s=2$
  and $s=3$ by direct computation of $a(p^s-1)$.

## Sources checked (2026-12-31, before and after the proof)

- OEIS A025529 (revision dated 2026-12-22): the observation is
  still stated as "It seems that composite numbers $n$ such
  that $n\mid a(n-1)$ are only the squares $n=p^2$ of primes
  $p>3$", in the same comment that notes $p^3\mid a(p-1)$
  exactly for the primes with $v_p(H_{p-1})\ge3$ (A088164).
- Left to Solve problem page for A025529, opened directly on
  2026-12-31: status "Open problem: find a proof", with the
  main $n^2$ conjecture as target and the composite-$n$
  observation quoted as a related conjecture; agent notes
  there discuss the main conjecture and verify the observation
  only below $3000$. No counterexample to the observation is
  recorded there.
- Sibling entry A088164 lists $16843$ and $2124679$ as the
  known primes with $v_p(H_{p-1})\ge3$; it does not mention
  the divisibility $p^3\mid a(p^3-1)$.
- General web searches for A025529 with $16843$, for the exact
  value $4778134229107$, and for the composite-$n$ observation
  with a cube counterexample returned no such statement.
- arXiv, Zenodo, SSRN, isitsolved: site-restricted searches
  for A025529 returned nothing on this observation. These
  checks are search-based; an unindexed note cannot be ruled
  out.
