# Sun's Conjecture 1.2(i): the remaining cases

**Author:** Hoechang Ray Kim

## Result

Let $p$ be an odd prime and $a\ge1$. If $p\equiv1\pmod3$ or $a>1$, then

$$
\sum_{k=0}^{\lfloor 5p^a/6\rfloor}\frac{\binom{2k}{k}}{16^k}
\equiv\left(\frac{3}{p^a}\right)\pmod{p^2},
$$

where the right-hand side is the Jacobi symbol.

This is Conjecture 1.2(i) of Z.-W. Sun (*Fibonacci numbers modulo cubes of
primes*, Taiwanese J. Math. 17 (2013), 1523–1543).

## Prior work and what is new here

- The case $p\equiv1\pmod3$ (all $a\ge1$) was proved by G.-S. Mao,
  *On a supercongruence conjecture of Z.-W. Sun*, Chin. Ann. Math. Ser. B
  43 (2022), 417–424; arXiv:2003.14221, Theorem 1.1. That case is cited,
  not reproved, here.
- Sun's half-sum up to $(p^a-1)/2$ is likewise cited.
- The manuscript in [`proof.md`](proof.md) treats the remaining cases:
  $p=3$, $a>1$, and $p>3$, $p\equiv2\pmod3$, $a>1$ (both parities of $a$),
  by reducing them to two prime-level congruences modulo $p$ and a digit
  argument. Together with Mao's case this gives the full conjecture.
- The excluded case $p\equiv2\pmod3$, $a=1$ is false in general
  (e.g. $p=5$ gives $14\not\equiv-1\pmod{25}$).

## Novelty status — read before citing

Novelty is **not established**. The searches recorded in
[`novelty.md`](novelty.md) found no proof of the remaining cases in the
checked framing literature or in follow-up records after Mao, so the
status is only at the level of **"no proof was found"** — this must not
be described as a first proof.

Explicit gaps in the novelty check:

- The Left to Solve item page was **not directly opened** in this check;
  no corresponding entry was found in an earlier candidate search, so
  attempter counts and reductions there could not be confirmed. This gap
  remains open.
- OpenAIRE listed one citation of Mao's paper whose identity was not
  independently confirmed.
- Formal Conjectures and Palomar were checked only in the earlier
  candidate search, not re-searched in the final check.

## Contents

- [`proof.md`](proof.md) — the manuscript: proof of the remaining cases,
  including Zeilberger certificates for the hypergeometric evaluations used.
- [`verify.md`](verify.md) — adversarial verification report: gaps found in
  earlier internal notes and their fixes, certificate checks, step-by-step
  audit, and numerical verification.
- [`novelty.md`](novelty.md) — framing and novelty check, with the search
  scope and the gaps above stated explicitly.
