# OEIS A250030 — Ianakiev's Conjecture 2

Hoechang Ray Kim, 2026-12-29.

## Statement

Put $f(m)=\sum_{p^e\parallel m}(p+e)$ (OEIS A008474), and let $S(n)$ be the sum of the
orbit obtained by iterating $f$ from $n>5$ until reaching 5 (excluding 5); then, except for
$n=8,9$, $n\nmid S(n)$. For $n=5$, $S(5)=0$, so the domain is stated explicitly as $n>5$.
Source: OEIS A250030, Ivan N. Ianakiev, 2015-05-06
(recorded as verified up to $n\le10^6$).

## Files

- `note.md` — the full paper proof.
- `certificate.py` — finite-range check: checks the conjecture up to $5<n\le5000$ and the
  base cases for the $S$ bounds up to $m\le1000$. Running it prints `ALL CHECKS PASSED`.
- `proof.md`, `verify.py` — an independently written second proof and its finite-range
  check ($n\le2000$). Both proofs underwent adversarial review.

## Method summary

Since $S(n)=n+S(f(n))$, we show that the tail sum $T=S(f(n))$ is not a multiple of $n$.
Establishing bounds by form ($f$ is at most $m/2+4$ for composite $m$, at most $m/3+5$ unless of the form
$2q$, and at most $m/4+7$ unless also of the form $3q$; $S$ is at most $3.5m+130$ for primes,
at most $2.5m+120$ for the form $2q$, and at most $2m+100$ for other composites) narrows
the possibility that $T$ is a multiple of $n$, for $n>5000$, to a single equation,
and that equation is in turn excluded by the bounds and a mod 3 argument. The case $n\le5000$ is checked by computation.

## Novelty check (2026-12-29, twice: before starting and after completion)

- OEIS A250030: Conjecture 2 still remains a conjecture, with no proof comment.
  Conjecture 1 (always reaching 5) has a proof outline from 2015, so it has no novelty;
  this record concerns Conjecture 2.
- Left to Solve: there is no A250030 entry itself (opening it directly gives 404). The sister entry
  A008474 concerns Conjecture 1 and has an accepted Lean proof.
  The absence of an entry was recorded as such and we proceeded.
- We searched Zenodo, arXiv, GitHub, and the web by A-number and key phrases, but
  did not find a proof of Conjecture 2. Since this is search-based, it is not a complete guarantee.
- There was no corresponding record in ray-math/proof-records.

## Limitations and assessment

- This is a small result. It closes one OEIS conjecture that nobody cares about.
- No Lean formalization was done. It is a paper proof + Python finite-range certificate.
- Novelty is at the level of not having been found by search; an unindexed prior proof may exist.
