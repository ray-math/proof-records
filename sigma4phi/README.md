# Even solutions of σ(n) = 4φ(n) with three distinct prime factors

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** If $n = 2^e p^a q^b$ ($e \ge 1$, $p < q$ odd primes,
$a, b \ge 1$) satisfies $\sigma(n) = 4\varphi(n)$, then $a = b = 1$ and,
with $M = 2^{e+1}-1$, $(p-1-2M)(q-1-2M) = 4M(M+1)$. Conversely every
such prime pair gives a solution $n = 2^e p q$. For fixed $e$ the
solutions are found by enumerating divisors of $4M(M+1)$. This is the
case left open by Broughan–Zhou (2014) in the $\omega(n) \le 3$
classification of $\varphi(n) \mid \sigma(n)$. Infinitude of solutions
is not addressed.

**Novelty.** "Not found" level: Broughan–Zhou (2014) explicitly left
quotient 4, $n$ even, $\omega(n) = 3$ unresolved and did not prove
$a = b = 1$; no later classification of this slice was found. See
novelty.md for places checked and remaining gaps. No priority claim.

**Verification.** Paper proof (LTE valuations, Zsigmondy, cyclotomic
localization $\Phi_c(p)$, $\Phi_d(q)$, parity patterns, 2-adic
valuation) plus verify.py: exact-arithmetic divisor enumeration for
$e \le 30$ (156 solutions, all of the form $2^e p q$), sieve check of
$\sigma(n) = 4\varphi(n)$ to $n \le 200000$, and exponent searches
finding no $a \ge 2$ or $b \ge 2$ solution in the ranges stated there.
Adversarial review passed (one strict-inequality statement corrected to
$\Phi_n(x) \le (x+1)^{\varphi(n)}$, with strictness recovered from
$q+1 < p^2$). No Lean formalization.
