# Five power values in OEIS A275288

Date: 2026-12-31

## Statement

For $m\ge1$, let $a(m)$ be the least $k$ such that there is a
finite set $B$ of distinct positive integers with
$\max B=k$, $m\in B$, and $\sum_{b\in B}1/b=1$ (OEIS
A275288). The entry records five conjectures, in shorthand
$a(2^n)=3n$, $a(3^n)=2n$, $a(5^n)=4n$, $a(6^n)=n$,
$a(7^n)=4n$, where the right-hand sides are multiples of the
argument $c^n$ itself (compare $a(8)=24$, $a(27)=54$,
$a(25)=100$, $a(36)=36$ in the entry).

**Theorem.** For every $n\ge1$,
$$
a(2^n)=3\cdot2^n,\qquad a(3^n)=2\cdot3^n,\qquad
a(5^n)=4\cdot5^n,\qquad a(6^n)=6^n,\qquad
a(7^n)=4\cdot7^n.
$$

The lower bounds are special cases of a general lower bound
recorded in the entry; the point here is the matching
constructions. The general tightness conjecture in the entry
is not addressed.

## The valuation lemma

**Lemma.** Let $B$ be a finite set of distinct positive
integers with $\sum_{b\in B}1/b=1$, and let $p$ be prime.
Put $V=\max_{b\in B}v_p(b)$ and
$$
M=\Bigl\{\frac{b}{p^V}:b\in B,\ v_p(b)=V\Bigr\},
\qquad S=\sum_{m\in M}\frac1m .
$$
Every $m\in M$ is prime to $p$, so $S$ is a $p$-adic
integer. If $V>0$ then $v_p(S)\ne0$.

*Proof.* Terms with $v_p(b)=V$ contribute $p^{-V}/m$ with
$m=b/p^V$. Terms with $v_p(b)<V$ contribute
$p^{-V}\cdot p^{V-v_p(b)}/(b/p^{v_p(b)})$, where the second
factor lies in $p\mathbf Z_p$. Hence
$$
1=\sum_{b\in B}\frac1b=p^{-V}(S+pT)
$$
for some $T\in\mathbf Z_p$. If $v_p(S)=0$ then $S+pT$ is a
$p$-adic unit and the right side has valuation $-V\ne0$,
contradicting that it equals $1$. $\square$

## Lower bounds

Let $B$ contain the target and have maximum $k$.

**$2^n$: $k\ge3\cdot2^n$.** Suppose $k<3\cdot2^n$. Since
$2^n\in B$, $V=\max v_2\ge n$; since every $b\le k<3\cdot2^n
<2^{n+2}$, $V\le n+1$. If $V=n$, an attaining element is
$m2^n$ with $m$ odd and $m<3$, so $m=1$. If $V=n+1$, an
attaining element is $m2^{n+1}$ with $m$ odd and $m<3/2$, so
$m=1$. Either way every attaining element equals $2^V$, so by
distinctness $M=\{1\}$, $S=1$, $v_2(S)=0$ with $V>0$,
contradicting the lemma.

**$3^n$: $k\ge2\cdot3^n$.** Suppose $k<2\cdot3^n$. Then
$V=n$, since $3^n\in B$ and $3^{n+1}>2\cdot3^n>k$. An
attaining element is $m3^n$ with $3\nmid m$ and $m<2$, so
$M=\{1\}$ and the lemma is contradicted as before.

**$5^n$ and $7^n$: $k\ge4p^n$ for $p\in\{5,7\}$.** Suppose
$k<4p^n$. Then $V=n$, since $p^n\in B$ and $p^{n+1}>4p^n>k$.
An attaining element is $mp^n$ with $p\nmid m$ and $m<4$, so
$M\subseteq\{1,2,3\}$, and $1\in M$ because $p^n\in B$. The
four possibilities give
$$
S\in\Bigl\{1,\ \frac32,\ \frac43,\ \frac{11}6\Bigr\},
$$
with numerators $1,3,4,11$, none divisible by $5$ or $7$.
Thus $v_p(S)=0$ with $V=n>0$, contradicting the lemma.

**$6^n$: $k\ge6^n$.** Immediate, since $6^n\in B$ and $k$
is the maximum.

## Constructions attaining the bounds

Each set below consists of distinct positive integers
(in the closed-form cases the extra elements have an odd
factor $3$, resp. a factor $2$ or $4$ times a power of $3$
or $5$, so they differ from the listed prime powers and
from each other), contains the target, has reciprocal sum
$1$, and has maximum equal to the lower bound; together
with the lower bounds this proves the theorem (and shows
$a$ is defined at these arguments).

**$2^n$:** $B=\{2,4,\dots,2^n,\ 3\cdot2^{n-1},\ 3\cdot2^n\}$.
Then
$$
\sum_{i=1}^n\frac1{2^i}
+\frac1{3\cdot2^{n-1}}+\frac1{3\cdot2^n}
=\Bigl(1-\frac1{2^n}\Bigr)+\frac1{2^n}=1.
$$

**$3^n$:** $B=\{2\}\cup\{3,3^2,\dots,3^n\}\cup\{2\cdot3^n\}$.
Then
$$
\frac12+\sum_{i=1}^n\frac1{3^i}+\frac1{2\cdot3^n}
=\frac12+\frac12\Bigl(1-\frac1{3^n}\Bigr)
+\frac1{2\cdot3^n}=1.
$$

**$5^n$:** $B=\{2,4\}\cup\{5,5^2,\dots,5^n\}\cup\{4\cdot5^n\}$.
Then
$$
\frac12+\frac14+\sum_{i=1}^n\frac1{5^i}+\frac1{4\cdot5^n}
=\frac34+\frac14\Bigl(1-\frac1{5^n}\Bigr)
+\frac1{4\cdot5^n}=1.
$$

**$7^n$:** induction. For $n=1$, $B=\{2,4,7,14,28\}$ has
reciprocal sum $\frac12+\frac14+\frac17+\frac1{14}
+\frac1{28}=1$ and maximum $28=4\cdot7$. Given such a set
for $7^n$ with maximum $4\cdot7^n$, replace $4\cdot7^n$ by
$7^{n+1}$, $2\cdot7^{n+1}$, $4\cdot7^{n+1}$. The reciprocal
sum is preserved since
$$
\frac1{7^{n+1}}+\frac1{2\cdot7^{n+1}}+\frac1{4\cdot7^{n+1}}
=\frac7{4\cdot7^{n+1}}=\frac1{4\cdot7^n},
$$
the three new elements exceed the old maximum, so
distinctness is preserved, the new set contains $7^{n+1}$,
and its maximum is $4\cdot7^{n+1}$.

**$6^n$:** induction. For $n=1$, $B=\{2,3,6\}$ has
reciprocal sum $1$ and maximum $6$. Given such a set for
$6^n$ with maximum $6^n$, replace $6^n$ by $2\cdot6^n$,
$3\cdot6^n$, $6^{n+1}$, using
$$
\frac1{2\cdot6^n}+\frac1{3\cdot6^n}+\frac1{6^{n+1}}
=\frac{3+2+1}{6^{n+1}}=\frac1{6^n}.
$$
As before distinctness is preserved, the new set contains
$6^{n+1}$, and its maximum is $6^{n+1}$.

## Certificate

`certificate.py` is a sanity check: it verifies the five
constructions in exact rational arithmetic for $n=1,\dots,10$
and the four subset sums used in the $p\in\{5,7\}$ lower
bound. The proof above does not depend on computation.

## References

[1] OEIS A275288, least $k$ such that a set of distinct
positive integers with maximum $k$ and containing $n$ has
reciprocal sum $1$ (revision dated 2020-03-09); the five
conjectures and the general lower bound quoted above.
