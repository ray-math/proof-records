# OEIS A377193, conjecture (ii): terms with the same squarefree kernel appear in order

Author: Hoechang Ray Kim. Date: 2026-12-30.

## Statement

OEIS A377193 is defined as the lexicographically earliest infinite
sequence of distinct positive integers such that a term $j$ whose
squarefree kernel $\operatorname{rad}(j)$ is a primorial (a product of
the first $k$ primes for some $k \ge 0$; in particular
$\operatorname{rad}(1) = 1$ counts, as the empty product) is followed
by a prime, whereas any other term $j$ is followed by a number all of
whose prime factors are $< q = \operatorname{Gpf}(j)$, the greatest
prime factor of $j$, and do not divide $j$. The OEIS comments spell out
the greedy form: after a primorial-kernel term, the next term is the
smallest prime not already listed; otherwise it is the smallest unused
product of powers of the non-divisor primes of $j$ below
$\operatorname{Gpf}(j)$.

(One comment cites A005932 for the primorial-kernel terms, while the
example and the cross-references cite A055932, the numbers whose prime
factors are an initial segment of the primes. We follow the definition
as written in words — $\operatorname{rad}(j)$ is a primorial — which
matches A055932 and the examples.)

Conjecture (ii) in the OEIS entry states that the sequence obeys
Selcoe's theorem (see A280864) for numbers with the same squarefree
kernel: for squarefree $r$, the terms of
$S_r = \{k : \operatorname{rad}(k) = r\}$ appear in the sequence in
increasing order.

**Theorem.** Conjecture (ii) holds: if $x < y$,
$\operatorname{rad}(x) = \operatorname{rad}(y)$, and both $x$ and $y$
appear as terms of A377193, then $x$ appears before $y$.

This says nothing about conjecture (i) (that the sequence is a
permutation of the positive integers with the primes in order), which
is not addressed here. In particular we do not prove that every
element of $S_r$ appears.

## Proof

**Step 1: the greedy rule gives the sequence.** We first check that
the lexicographically earliest sequence is produced by the greedy rule
above. The first term is $1$: it is the smallest positive integer, and
the construction below shows an infinite sequence starting from $1$
exists. Given any finite list of distinct terms ending in $j$ that
obeys the rule so far, a next term always exists:

- If $\operatorname{rad}(j)$ is a primorial, there are infinitely many
  primes, so an unused prime exists.
- Otherwise $j > 1$ (since $\operatorname{rad}(1) = 1$ is a primorial),
  so $\operatorname{Gpf}(j)$ is defined. The set
  $P = \{p \text{ prime} : p < \operatorname{Gpf}(j),\ p \nmid j\}$ is
  nonempty: if every prime below $\operatorname{Gpf}(j)$ divided $j$,
  the prime divisors of $j$ would be exactly the primes up to
  $\operatorname{Gpf}(j)$, making $\operatorname{rad}(j)$ a primorial,
  contrary to assumption. For any $p \in P$ the powers $p^e$ are
  infinitely many admissible next terms, so an unused one exists.

Hence the greedy choice — smallest unused prime after a
primorial-kernel term, smallest unused integer all of whose prime
factors lie in $P$ otherwise — can be iterated indefinitely, producing
an infinite sequence obeying the rule. Any other infinite sequence
obeying the rule first differs from this one at some position, where
the greedy term is by construction the smallest admissible unused
value, so the greedy sequence is lexicographically earliest. This is
A377193. (The product form in the OEIS comment allows the value $1$,
but $1$ is the first term and terms are distinct, so this is harmless.)

**Step 2: order inside a kernel class.** Suppose $y$ appears as a term
and $x < y$ with $\operatorname{rad}(x) = \operatorname{rad}(y)$. We
show $x$ appears before $y$. Suppose not; then $x$ is unused at the
moment $y$ is chosen.

If $y = 1$ there is no such $x$. If $y$ is prime, then
$\operatorname{rad}(x) = y$ forces $y \mid x$, contradicting $x < y$.
So $y$ is composite; in particular $y$ is not the first term, so $y$
was chosen immediately after some term $j$.

The term $j$ cannot have primorial kernel, because then the next term
would be prime, whereas $y$ is composite. So $y$ was chosen by the
second branch of the rule: with
$P = \{p \text{ prime} : p < \operatorname{Gpf}(j),\ p \nmid j\}$,
$y$ is the smallest unused positive integer all of whose prime factors
lie in $P$.

Since $\operatorname{rad}(x) = \operatorname{rad}(y)$, $x$ and $y$
have exactly the same set of prime divisors. Every prime divisor of
$y$ lies in $P$, so every prime divisor of $x$ also lies in $P$; that
is, $x$ was an admissible candidate at the same step. But $x < y$ and
$x$ was unused, contradicting the minimality of $y$.

Therefore $x$ appears before $y$. Applying this to every pair in
$S_r$ shows the terms of $S_r$ that appear do so in increasing order.
∎

## Remarks

The argument uses only that the admissible set at a non-primorial step
is determined by a set of allowed primes: whenever a composite term is
the smallest unused integer whose prime factors come from an allowed
set, every smaller integer with the same prime divisors was already
used. The same observation is what underlies Selcoe's theorem for
A280864; the point here is that it applies verbatim to A377193 once
the greedy description is justified.
