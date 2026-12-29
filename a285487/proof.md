# limsup a(n)/n ≤ 1 for OEIS A285487

Author: Hoechang Ray Kim
Date: 2026-12-30

## Statement

Let $a$ be OEIS A285487: the lexicographically earliest sequence of
distinct positive integers such that $\omega(a(n-1)a(n)) \ge 5$ for all
$n \ge 2$, where $\omega(m)$ is the number of distinct prime factors of
$m$. It is known (OEIS comment) that $a$ is a permutation of the
positive integers, and it is conjectured that $a(n) \sim n$.

**Theorem.** $\limsup_{n\to\infty} a(n)/n \le 1$.

This is the upper half of the conjecture only. It does not prove
$a(n) \sim n$; the lower bound $\liminf a(n)/n \ge 1$ is not addressed.

The same proof works for every fixed threshold $k \ge 1$ in place of 5
(the sequences $d_k$ of OEIS A285655, with $d_5$ = A285487): in each
case $\limsup d_k(n)/n \le 1$.

## Proof

Fix $\varepsilon > 0$. We show $a(n) \le (1+\varepsilon)n$ for all
large $n$.

Consider the moment just before $a(n)$ is chosen. Exactly $n-1$
positive integers have been used, so the number of unused integers in
$[1, X]$, where $X = (1+\varepsilon)n$, is at least
$\lfloor X \rfloor - (n-1) \ge \varepsilon n - 1$.

Suppose $a(n) > X$. Then every unused integer $x \le X$ was ineligible,
i.e. $\omega(a(n-1)x) \le 4$. Since
$\omega(a(n-1)x) \le \omega(a(n-1)) + \omega(x)$ and also
$\omega(a(n-1)x) \ge \max(\omega(a(n-1)), \omega(x))$, ineligibility
forces $\omega(x) \le 4$ (indeed, if $\omega(x) \ge 5$ or
$\omega(a(n-1)) \ge 5$ then $x$ would be eligible). Hence all
$\ge \varepsilon n - 1$ unused integers up to $X$ satisfy
$\omega(x) \le 4$.

We show this is impossible for large $n$ because
$\#\{x \le X : \omega(x) \le 4\} = o(X)$.

Let $S(x) = \#\{p \le \sqrt{X} : p \mid x\} \le \omega(x)$, and let
$\mu = \sum_{p \le \sqrt{X}} 1/p = \log\log X + O(1)$ (Mertens' theorem
for primes). Then

$$\sum_{x \le X} S(x) = \sum_{p \le \sqrt{X}} \lfloor X/p \rfloor
= X\mu + O(\pi(\sqrt{X})) = X\mu + o(X),$$

$$\sum_{x \le X} S(x)^2
= \sum_{p \le \sqrt{X}} \lfloor X/p \rfloor
+ \sum_{\substack{p \ne q \\ p,q \le \sqrt{X}}} \lfloor X/(pq) \rfloor
\le X\mu + X\mu^2.$$

Therefore, expanding
$\sum_{x\le X}(S(x)-\mu)^2 = \sum S(x)^2 - 2\mu\sum S(x) + \lfloor X\rfloor\mu^2$,
the $X\mu^2$ terms cancel and
$\sum_{x \le X} (S(x) - \mu)^2 \le X\mu + o(X\mu) = O(X \log\log X)$,
the usual Turán–Kubilius second-moment bound. By Chebyshev's
inequality, for large $X$,

$$\#\{x \le X : \omega(x) \le 4\}
\le \#\{x \le X : |S(x) - \mu| \ge \mu - 4\}
\le \frac{O(X \log\log X)}{(\mu-4)^2} = o(X).$$

But $\varepsilon n - 1$ is a positive proportion of $X = (1+\varepsilon)n$,
contradicting $o(X)$ for large $n$. Hence $a(n) \le (1+\varepsilon)n$
for all large $n$. Since $\varepsilon > 0$ was arbitrary,
$\limsup a(n)/n \le 1$. ∎

## Remarks

- The argument uses only the greedy rule and the density-zero fact for
  $\{\omega \le 4\}$; it does not use that $a$ is a permutation.
- Replacing 5 by any fixed $k$ and 4 by $k-1$ gives
  $\limsup d_k(n)/n \le 1$ for the whole family $d_k$.
- Numerical check (`verify.py`): the first 20 terms agree with OEIS;
  $\max_{50000 \le n \le 100000} a(n)/n \approx 1.0006$, consistent
  with the theorem. This is a sanity check, not part of the proof.

## Novelty disclosure

No previous proof of this bound was found in the sources checked
(see `novelty.md`). This is a "not found" statement, not a priority
claim. The full conjecture $a(n) \sim n$ remains open as far as the
checked sources show; only the upper half is proved here.
