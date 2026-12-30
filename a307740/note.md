# Multiply-perfect numbers are terms of OEIS A307740

Date: 2026-12-30

## Statement

OEIS A307740 lists the positive integers $k$ such that

$$k \mid \operatorname{lcm}(\tau(k), \sigma(k)),$$

where $\tau(k)$ is the number of positive divisors of $k$ and
$\sigma(k)$ is the sum of the positive divisors of $k$. Its initial
terms are $1, 2, 6, 12, 24, 28, 40, 84, 120, 252, 360, 496, 672,
2480, 3276, 4680, 7440, 8128, 30240, 32760, \dots$

The conjecture recorded in the entry is:

> Multiply-perfect numbers (OEIS A007691) are terms of A307740.

A positive integer $k$ is multiply-perfect if $\sigma(k)$ is an integer
multiple of $k$, i.e. $\sigma(k) = t k$ for some positive integer $t$
(the abundancy index). This includes $k = 1$ with $t = 1$, since
$\sigma(1) = 1$.

**Theorem.** Every multiply-perfect number $k$ satisfies
$k \mid \operatorname{lcm}(\tau(k), \sigma(k))$; that is, A007691 is a
subsequence of A307740.

## Proof

Let $k$ be multiply-perfect, so $\sigma(k) = t k$ for a positive
integer $t$. In particular $k \mid \sigma(k)$. By the definition of the
least common multiple, $\sigma(k) \mid
\operatorname{lcm}(\tau(k), \sigma(k))$. Divisibility is transitive,
hence

$$k \mid \sigma(k) \mid \operatorname{lcm}(\tau(k), \sigma(k)),$$

so $k$ is a term of A307740. $\square$

The value of $\tau(k)$ plays no role: the same argument shows that
*every* $k$ with $k \mid \sigma(k)$ is a term, and more generally that
$k$ is a term whenever $k$ divides any one of the two arguments of the
lcm. The boundary case $k = 1$ is included:
$\tau(1) = \sigma(1) = 1$ and $1 \mid \operatorname{lcm}(1,1) = 1$.

## Remark: a prime-wise characterisation of the terms

For context, the terms of A307740 admit the following exact
description, which shows precisely where $\tau$ does matter.

**Lemma.** For a positive integer $k$, let

$$r(k) = \prod_{\substack{p \text{ prime} \\ v_p(k) > v_p(\sigma(k))}} p^{v_p(k)}.$$

Then $k$ is a term of A307740 if and only if $r(k) \mid \tau(k)$.

*Proof.* The condition $k \mid \operatorname{lcm}(\tau(k), \sigma(k))$
holds if and only if for every prime $p$,

$$v_p(k) \le \max\bigl(v_p(\tau(k)),\, v_p(\sigma(k))\bigr).$$

If $v_p(k) \le v_p(\sigma(k))$ this is automatic. If
$v_p(k) > v_p(\sigma(k))$ it is equivalent to
$v_p(\tau(k)) \ge v_p(k)$. Collecting the latter primes gives exactly
the condition $r(k) \mid \tau(k)$. $\square$

For multiply-perfect $k$ one has $v_p(\sigma(k)) \ge v_p(k)$ for every
$p$, so $r(k) = 1$ and the lemma recovers the theorem. The converse of
the theorem is false: A307740 has terms that are not multiply-perfect,
for example $k = 2$ ($\tau(2) = 2$, $\sigma(2) = 3$,
$\operatorname{lcm}(2,3) = 6$), and likewise $12, 24, 40, 84, 252,
360, \dots$ In those cases the missing prime powers of $k$ relative to
$\sigma(k)$ are supplied by $\tau(k)$, as the lemma describes.

## Verification

The proof above is complete for all positive integers $k$ and needs no
computation. As a sanity check, `certificate.py` (standard library
only) verifies, with two independent implementations of $\sigma$ and
$\tau$:

- by a divisor sieve, that every multiply-perfect $k \le 200000$
  (namely $1, 6, 28, 120, 496, 672, 8128, 30240, 32760$) is a term of
  A307740, and that the terms $\le 10000$ agree with the initial
  segment recorded in the OEIS;
- the lemma's characterisation for all $k \le 5000$;
- by prime factorisation via trial division, that each of the 27
  multiply-perfect numbers listed in A007691 (up to $403031236608$)
  satisfies $k \mid \operatorname{lcm}(\tau(k), \sigma(k))$.

## Size assessment

This is a very small result: the conjecture as recorded in A307740 is
an immediate consequence of the definitions, via transitivity of
divisibility. It is recorded here for completeness, with the lemma
above as the only additional content. No classification of the terms
of A307740 is claimed beyond the lemma, and nothing is proved about
the existence or infinitude of multiply-perfect numbers.
