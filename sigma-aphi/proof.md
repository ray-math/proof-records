# Squarefree solutions of σ(n) = a·φ(n) with ω(n) = 4 and a ≥ 3

Author: Hoechang Ray Kim. Date: 2026-12-30.

## Theorem

Let $n$ be squarefree with exactly four distinct prime factors, and let
$a \ge 3$ be an integer with $\sigma(n) = a\,\varphi(n)$. Then
$3 \le a \le 12$, $a \ne 11$, and writing $n = p_1p_2p_3p_4$ with
$p_1 < p_2 < p_3 < p_4$ primes, the complete list of solutions is:

| $a$ | $(p_1,p_2,p_3,p_4)$ |
|---|---|
| 3 | (3,7,29,41), (3,11,13,29), (3,11,17,19) |
| 4 | (2,11,23,109), (2,13,17,127), (2,13,19,71), (2,13,23,43), (2,13,29,31), (2,17,19,31), (3,5,11,19) |
| 5 | (2,5,23,109), (2,7,13,29), (2,7,17,19) |
| 6 | (2,5,11,19) |
| 7 | (2,3,19,41), (2,5,7,13) |
| 8 | (2,3,11,19) |
| 9 | (2,3,7,17) |
| 10 | (2,3,5,19) |
| 11 | none |
| 12 | (2,3,5,7) |

20 solutions in total. Non-squarefree $\omega(n)=4$ solutions, and the case
$a=2$, are outside the scope of this note.

## Proof

Since $n$ is squarefree,
$\sigma(n) = \prod (p_i+1)$ and $\varphi(n) = \prod (p_i-1)$, so the
equation is

$$\prod_{i=1}^{4} \frac{p_i+1}{p_i-1} = a. \tag{1}$$

The function $f(x) = (x+1)/(x-1) = 1 + 2/(x-1)$ is strictly decreasing for
$x > 1$. Hence the left side of (1) is maximized at the four smallest
primes $(2,3,5,7)$, where it equals $3 \cdot 2 \cdot \frac32 \cdot
\frac43 = 12$. So $a \le 12$, and it suffices to solve (1) for each
$a \in \{3,\dots,12\}$.

Fix $a$. We determine $p_1, p_2, p_3$ by a finite recursion and then
$p_4$ is forced. Precisely, suppose primes $p_1 < \dots < p_j$ ($j \le 2$)
have been chosen and put $R = a / \prod_{i\le j} f(p_i)$, the ratio still
to be supplied by the remaining $k = 4-j$ primes. Since those primes are
all $\ge$ the next candidate $p$ and $f$ is decreasing, each remaining
factor is at most $f(p)$, so a necessary condition for the next prime to
be $p$ (or larger) is

$$f(p)^k \ge R. \tag{2}$$

For fixed $k$ and $R > 1$, condition (2) holds only for finitely many
primes $p$ (as $f(p) \to 1$), so at each of the first three levels only
finitely many choices need to be tried. A choice is only continued when
$f(p) < R$, since the factors still to come are each $>1$; thus $R > 1$
throughout, as any partial product of a genuine solution is strictly
less than $a$.

Once $p_1, p_2, p_3$ are chosen, (1) forces $f(p_4) = R$ with
$R = a/(f(p_1)f(p_2)f(p_3)) > 1$, i.e.

$$p_4 = \frac{R+1}{R-1}, \tag{3}$$

so there is at most one candidate for $p_4$, which is accepted exactly
when it is an integer, prime, and larger than $p_3$.

This recursion is a complete search: every solution of (1) passes
condition (2) at each level, so it is generated; and every generated
quadruple satisfies (1) by construction. The search tree is tiny:
`verify.py` carries it out in exact rational arithmetic for
$a = 3, \dots, 12$ (101 recursion nodes in total across all $a$, counting
the root call for each $a$), and obtains exactly the 20 quadruples in the
table, with none for $a = 11$. Each listed quadruple is also checked
directly against $\prod(p_i+1) = a\prod(p_i-1)$.

As an independent sanity check, `verify.py` also sieves all
$n \le 300000$, computing $\sigma(n)$, $\varphi(n)$, squarefreeness and
$\omega(n)$ directly, and confirms that the squarefree $\omega(n)=4$
solutions with integer ratio $a \ge 3$ in that range are exactly the
products of the 20 quadruples above. (The largest is
$2\cdot13\cdot17\cdot127 = 56134$.) Completeness, however, rests on the
recursion, not on the sieve bound. ∎

## Remarks

- The case $a=2$ (8 squarefree $\omega(n)=4$ solutions) is recorded
  separately in the `sigma2phi` folder of this repository; together the
  two notes classify all squarefree $\omega(n)=4$ solutions with integer
  ratio $a \ge 2$.
- Broughan–Delbourgo (2013) classified $\sigma(n)=2\varphi(n)$ for
  $\omega(n)\le 3$ and bounded the number of squarefree solutions with
  $\omega(n)=k$ (their Theorem 2 gives a count bound, not a list);
  Broughan–Zhou (2014) classified $\varphi(n)\mid\sigma(n)$ for at most
  three prime factors, with one stated exception. The explicit
  $\omega(n)=4$, $a\ge3$ list above was not found in those papers or
  elsewhere; see `novelty.md`. Novelty is claimed only at the "not found"
  level.
- Verification level: paper proof (the reduction above) plus a rerunnable
  exact-arithmetic computation certificate (`verify.py`). No Lean
  formalization.

## References

- K. A. Broughan and D. Delbourgo, *On the Ratio of the Sum of Divisors
  and Euler's Totient Function I*, J. Integer Sequences 16 (2013),
  Article 13.8.8.
- K. A. Broughan and Q. Zhou, *On the Ratio of the Sum of Divisors and
  Euler's Totient Function II*, J. Integer Sequences 17 (2014),
  Article 14.9.2.
- OEIS A062699 ($\sigma(k)=2\varphi(k)$), A068390 ($\sigma(k)=4\varphi(k)$),
  A104900 ($\sigma(k)=6\varphi(k)$), A104901 ($\sigma(k)=8\varphi(k)$),
  A074891 ($\sigma(n)=\varphi(3n)$).
