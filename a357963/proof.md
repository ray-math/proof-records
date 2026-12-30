# OEIS A357963: permutation and primes in natural order

Hoechang Ray Kim

30 December 2026

## Statement

Let $a(1)=1$, $a(2)=2$, and for $n\ge 3$ define $a(n)$ as follows.
Write $P(x)$ for the set of prime divisors of $x$.
If $P(a(n-1))\setminus P(a(n-2))$ is nonempty, then $a(n)$ is the minimum,
over $p\in P(a(n-1))\setminus P(a(n-2))$, of the least multiple of $p$
that has not occurred among $a(1),\dots,a(n-1)$.
Otherwise $a(n)$ is the least multiple of the squarefree kernel
$\operatorname{rad}(a(n-1))$ that has not occurred before.
This is OEIS A357963.

**Theorem.** The sequence is a permutation of the positive integers, and
the prime terms occur in natural (increasing) order.

The $2p,p,3p$ pattern for odd primes, also conjectured in the OEIS entry,
is not claimed here.

## Notation

Terms are distinct by construction. For $n\ge 3$, $a(n)$ is always the
least previously unused multiple of some integer $d\ge 2$: either a prime
$p\in P(a(n-1))\setminus P(a(n-2))$ attaining the minimum (a *selector*
prime), or $d=\operatorname{rad}(a(n-1))$ in the fallback case.
We call such a $d$ the *divisor* used at step $n$.
Every multiple of $d$ smaller than $a(n)$ has occurred before step $n$.

## Lemma 1 (first divisibility is in natural order)

If a prime $q$ first divides a term $a(t)$, then every prime $r<q$
divides some term before $a(t)$.

*Proof.* For $q=2$ there is nothing to prove. Let $q$ be odd, so $t\ge3$,
and write $a(t)=qs$. Let $d$ be the divisor used at step $t$, so $a(t)$
is the least unused multiple of $d$. Since $q\nmid a(t-1)$, $q\nmid d$
(in the selector case $d$ is a prime divisor of $a(t-1)$ different from
$q$; in the fallback case every prime factor of $d$ divides $a(t-1)$).
Hence $d\mid s$, and $s\ge d\ge2$.

Suppose $r<q$ divides no term before $a(t)$. Then $rs$ is a multiple of
$d$ smaller than $a(t)=qs$, and $rs$ has not occurred before step $t$
(otherwise $r$ would divide that earlier term). This contradicts the
choice of $a(t)$ as the least unused multiple of $d$. ∎

In particular, every prime divisor of $a(t)$ other than $q$ is $<q$:
a prime divisor $R>q$ of $a(t)$ would, by the lemma applied to $R$,
force $q$ to divide an earlier term.

## Lemma 2 (every prime divides some term)

*Proof.* Suppose not, and let $q$ be the smallest prime dividing no
term. By Lemma 1, no prime $\ge q$ divides any term: a prime $R>q$
dividing a term would force $q$ to divide an earlier term. Thus every
term is $q$-smooth (all prime factors $<q$).

For $n\ge3$, $a(n)$ is the least unused multiple of a divisor $d$ which
is either a prime $<q$ or a product of distinct primes $<q$; in either
case $d\le D$ for a constant $D$ depending only on $q$. Among the $n$
multiples $d,2d,\dots,nd$ at most $n-1$ have occurred before step $n$,
so $a(n)\le nd\le Dn$. Hence the first $N$ terms are $N$ distinct
$q$-smooth integers, all $\le CN$ for a constant $C$. But a $q$-smooth
integer $\le CN$ is determined by the exponents of the finitely many
primes $<q$, each exponent at most $\log_2(CN)$; there are only
$O((\log N)^k)$ such integers, where $k$ is the number of primes $<q$.
For large $N$ this is $<N$, a contradiction. ∎

## Lemma 3 (every prime divides infinitely many terms)

*Proof.* Fix a prime $p$ and suppose $p$ divides only finitely many
terms. Let $q>p$ be prime and let $a(t)=qs$ be the first term divisible
by $q$, with divisor $d\mid s$ as in Lemma 1. The number $ps$ is a
multiple of $d$ smaller than $a(t)$, so $ps$ occurred before step $t$.
Since $ps$ is divisible by $p$, it belongs to the finite set of
$p$-divisible terms; hence $s$ is bounded independently of $q$, and so
is $d\le s$.

But every multiple of $d$ smaller than $a(t)$ occurred before step $t$.
In particular all multiples of $\operatorname{lcm}(d,p)$ below
$a(t)\ge2q$ occurred, and there are at least $2q/(dp)-1$ of them.
With $d$ bounded and $q$ arbitrary, this gives arbitrarily many
distinct $p$-divisible terms, contradicting the assumption. ∎

## Lemma 4 (no prime divides all sufficiently late terms)

*Proof.* Suppose a prime $p$ divides every term $a(j)$ with $j\ge T$.
Only finitely many terms are not divisible by $p$; let $M$ be the
largest such term ($M\ge1$ since $a(1)=1$).

Let $q>p$ be prime, let $a(t)$ be the first term divisible by $q$,
with $t>T$, and consider $a(t+1)$. Since $q\in P(a(t))\setminus
P(a(t-1))$, the selector set at step $t+1$ is nonempty and contains
$q$; the least unused multiple of $q$ is $q$ itself ($q$ has not
occurred as a term, for that term would be divisible by $q$ earlier).
Hence $a(t+1)\le q$. Also $p\mid a(t+1)$ since $t+1>T$, and
$a(t+1)\ne q$ since $q>p$ is prime. So $a(t+1)<q$ and $a(t+1)$ is the
least unused multiple of some selector prime
$r\in P(a(t))\setminus P(a(t-1))$ with $r\ne p$ (as $p\mid a(t-1)$) and
$r\ne q$ (else $q\mid a(t+1)\le q$ forces $a(t+1)=q$).

The multiples $r,2r,\dots,(p-1)r$ are all smaller than $a(t+1)$
(because $p\mid a(t+1)$ and $r\mid a(t+1)$ with $r\ne p$ give
$a(t+1)\ge pr$), so they all occurred before step $t+1$. None of them
is divisible by $p$, so each is at most $M$; in particular
$(p-1)r\le M$, and $r$ is bounded independently of $q$.

As $q$ varies over infinitely many primes, the first-divisibility
positions $t$ are strictly increasing by Lemma 1, so the terms
$a(t+1)$ are distinct, hence unbounded. Choose one with $a(t+1)>M+2r$. Let $k$ be
the least integer $>M/r$ not divisible by $p$; then $k\le M/r+2$, so
$M<kr\le M+2r<a(t+1)$. Thus $kr$ is a multiple of $r$ smaller than the
least unused multiple $a(t+1)$, so $kr$ occurred before step $t+1$.
But $kr$ is not divisible by $p$ and $kr>M$, contradicting the choice
of $M$. ∎

## Permutation

Suppose some positive integer never occurs, and let $m$ be the least
such. Let $p$ be a prime divisor of $m$, and let $T$ be such that every
integer $<m$ occurs among $a(1),\dots,a(T)$. For every step $n>T$,
$a(n)\ge m$ (terms are distinct and all values $<m$ are already used),
and $a(n)\ne m$. If $p$ were a selector prime at step $n$, then
$a(n)$ would be at most the least unused multiple of $p$, which is at
most $m$ since $m$ is an unused multiple of $p$; hence $a(n)=m$, a
contradiction. So $p$ is never a selector prime at any step $n>T$.

Consequently, if $j>T$ and $p\mid a(j)$, then looking at step $j+1>T$,
$p\mid a(j)$ and $p$ is not a selector prime, so $p\mid a(j-1)$.
Iterating, $p$ divides every term from $a(T)$ up to $a(j)$. By Lemma 3,
$p$ divides terms arbitrarily far out, so $p$ divides every term
$a(j)$ with $j\ge T$. This contradicts Lemma 4. Hence every positive
integer occurs, and distinctness makes the sequence a permutation. ∎

## Primes in natural order

We use a sharper form of the first-divisibility argument.

**Lemma 5.** Let $q$ be an odd prime and let $a(t)$ be the first term
divisible by $q$. Then $a(t)=dq$, where $d$ is the divisor used at
step $t$, and $a(t+1)=q$.

*Proof.* Since $a(1)=1$ and $a(2)=2$ are not divisible by $q$, $t\ge3$
and $q\nmid a(t-1)$. Let $d$ be the divisor used at step $t$: either a
selector prime attaining the minimum, or $\operatorname{rad}(a(t-1))$
in the fallback case. In both cases $a(t)$ is the least unused
multiple of $d$, $d\ge2$, and $q\nmid d$ (every prime factor of $d$
divides $a(t-1)$). Since $d\mid a(t)$ and $q\mid a(t)$ with
$\gcd(d,q)=1$, we have $dq\mid a(t)$, so $a(t)\ge dq$. On the other
hand $dq$ is a multiple of $d$ that has not occurred before step $t$
(any earlier occurrence would be a term divisible by $q$), so the
least unused multiple of $d$ satisfies $a(t)\le dq$. Hence $a(t)=dq$.

Therefore $P(a(t))=P(d)\cup\{q\}$, and every prime in $P(d)$ divides
$a(t-1)$, while $q\nmid a(t-1)$. So the selector set at step $t+1$ is
exactly $\{q\}$, and $a(t+1)$ is the least unused multiple of $q$.
The number $q$ itself is unused: it did not occur before step $t$
(that term would be divisible by $q$), and $a(t)=dq>q$. Hence
$a(t+1)=q$. ∎

Now let $r<q$ be primes. If $r=2$, then $r$ occurs at position $2$,
before any other prime term. Otherwise both are odd. By Lemma 2 each
divides some term; let $t_r,t_q$ be the first such positions. By
Lemma 1, $r$ divides a term before $a(t_q)$, so $t_r<t_q$. By Lemma 5,
the term $r$ occurs at position $t_r+1$ and the term $q$ at position
$t_q+1$, so $r$ occurs before $q$. Thus prime terms occur in natural
order. ∎

## Numerical check

`verify.py` recomputes 200,000 terms directly from the rule, matches the
first 27 published terms, and checks distinctness, that prime terms are
increasing, and that first divisibility by primes is in increasing
order. This is a sanity check only; the proof above does not use it.

## Novelty and scope

No earlier proof was found; see `novelty.md`. This is a statement about
the search, not a priority claim. The sibling sequence A357992 (selector
based on $a(n-2)$) has an accepted Lean proof on Left to Solve for the
same two properties under its different rule; it does not cover
A357963. The $2p,p,3p$ pattern is not proved here.
