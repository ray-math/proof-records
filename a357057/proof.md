# The boundary-ratio prime pattern for A356886 (OEIS A357057)

Author: Hoechang Ray Kim
Date: 2026-12-30

## Statement

Let $a$ be OEIS A356886: $a(1)=1$; if $n$ is a power of $2$ then
$a(n)=n$; otherwise, writing $2^m$ for the least power of $2$ with
$2^m>n$ and $k=2^m-n$, $a(n)$ is the smallest odd prime multiple of
$a(k)$ that has not occurred among $a(1),\dots,a(n-1)$.
(Note $1\le k<2^{m-1}<n$.) Let $p_j$ be the $j$-th prime
($p_1=2,p_2=3,\dots$) and put
$b(n)=a(2^n+1)/a(2^n-1)$, the sequence A357057.

**Theorem.** $b(1)=b(2)=b(3)=3$. For $s\ge1$, on the block of indices
$m=N_s,\dots,N_s+s+1$ of length $s+2$, where
$N_s=4+\frac{(s-1)(s+4)}2$, the values of $b$ are
$$p_B,\ p_B,\ p_{B+1},\ \dots,\ p_{B+s},
\qquad B=2+\frac{s(s+1)}2.$$
Thus from $m=4$ on, $b$ consists of a repeated prime, then $s$ primes
standing alone, then the next prime repeated, then $s+1$ primes
standing alone, and so on; every prime from $5$ on occurs once or
twice consecutively, in order ($3$ occurs three times, in
$b(1)=b(2)=b(3)$). This is Scheuerle's conjecture on
A357057, with the initial terms $3,3,3$ as the only exception to the
block description.

## Preliminaries

Values are distinct: a non-power term is chosen unused, and a power
$2^m$ cannot equal an earlier term, since earlier powers of two are
smaller and every earlier non-power term has an odd prime factor (its
multiplier). Also $a(k)=1$ only for $k=1$.

**Lemma 1 (prime positions).** $a(2^j-1)=p_j$ for $j\ge2$.

*Proof.* Induction on $j$. The parent of $n=2^j-1$ is $k=1$, so
$a(n)$ is the smallest odd prime not used before $n$. By induction
$p_2,\dots,p_{j-1}$ occur at $2^t-1<n$. If $p_j$ occurred at some
$n'<n$, then $n'$ is not a power of two and $a(n')=a(k')q$ with $q$
an odd prime, so $a(k')\in\{1,p_j\}$; $a(k')=p_j$ would repeat a
value, so $a(k')=1$, $k'=1$, $n'=2^t-1$ with $t<j$, giving
$a(n')=p_t$ (or $1$ if $t=1$), a contradiction. Hence the smallest
unused odd prime is $p_j$. ∎

Call $n$ a *child* of $k$ if $n=2^m-k$ for some $m$ with
$k<2^{m-1}$; then $a(n)=a(k)q$ for an odd prime $q$, the
*multiplier*. By Lemma 1 and distinctness, the unique index with
value $p_j$ ($j\ge2$) is $2^j-1$, whose children are
$2^m-2^j+1$ for $m\ge j+1$. Write $c_j(s)$ for the prime index of the
multiplier at the child $2^{j+s}-2^j+1$ ($s\ge1$); thus
$a(2^{j+s}-2^j+1)=p_j\,p_{c_j(s)}$, and $b(j)=p_{c_j(1)}$ since
$2^j+1=2^{j+1}-2^j+1$ has parent $2^j-1$.

**Lemma 2 (where a semiprime can first occur).** If $i\ne j$ are
$\ge2$ and $a(n)=p_ip_j$, then $n$ is a child of $2^i-1$ with
multiplier $p_j$, or a child of $2^j-1$ with multiplier $p_i$. If
$a(n)=p_j^2$, then $n$ is a child of $2^j-1$ with multiplier $p_j$.

*Proof.* $n$ is not a power of two, and $a(n)=a(k)q$ with $q$ an odd
prime, so $a(k)$ is $p_i$ or $p_j$ (resp. $p_j$); conclude by the
uniqueness of prime positions. ∎

## The index sequence $\beta$

Define $\beta(2)=\beta(3)=2$, and for $s\ge1$ and
$m\in[N_s,N_s+s+1]$ as in the theorem,
$\beta(N_s)=2+\frac{s(s+1)}2$ and
$\beta(N_s+r)=\beta(N_s)+r-1$ for $1\le r\le s+1$.
So $\beta=2,2,3,3,4,5,5,6,7,8,8,9,10,11,12,12,\dots$
Put $f(j)=2j-\beta(j)+1$.

**Lemma 3.** (i) $\beta$ is nondecreasing with increments $0$ or $1$,
and $\beta(m)<m$ for $m\ge4$.
(ii) For $m\ge4$, $\beta(m)=\min\{j\ge2:f(j)\ge m\}$; in particular
$f(\beta(m))\ge m$, and $f(t)<m$ for $t<\beta(m)$.
(iii) If $2\le j<t\le f(j)$ then $t-\beta(t)\le j-\beta(j)+1$ and
$\beta(t)\le j$.

*Proof.* (i) is immediate from the block definition: within a block
$\beta$ repeats once then increases by $1$, the last value of block
$s$ is $2+\frac{s(s+1)}2+s=1+\frac{(s+1)(s+2)}2$, one less than the
first value $2+\frac{(s+1)(s+2)}2$ of block $s+1$, and
$\beta(m)\le\beta(N_s)+s<N_s\le m$ for $m$ in block $s$ since
$\beta(N_s)+s=2+\frac{s(s+3)}2<4+\frac{(s-1)(s+4)}2=N_s$.
For (ii), $f(2)=3$, $f(3)=5$, $f(4)=6$ give $m=4,5,6$. Let $m$ lie in
block $s\ge2$. For $j$ in block $s-1$, $f(j)=N_s-1$ at the block
start $j=N_{s-1}$ and $f(N_{s-1}+u)=N_{s-1}+u+s+1$ for $u\ge1$
(since there $\beta(j)=j-s$), while $f$ is increasing on earlier
blocks with values $<N_s-1$ at their ends... more precisely
$f(j)\le f(N_{s-1})=N_s-1$ for $j\le N_{s-1}$ because $f$ increases
by $1$ or $2$ at each step by (i). If $m=N_s$, the first $j$ with
$f(j)\ge m$ is $N_{s-1}+1=2+\frac{s(s+1)}2=\beta(N_s)$. If
$m=N_s+r$, $1\le r\le s+1$, the first such $j$ is $N_{s-1}+r$
(since $f(N_{s-1}+u)=N_s+u$ for $1\le u\le s$, and for $r=s+1$,
$j=N_s$ with $f(N_s)=N_s+s+1=m$ while $f(N_s-1)=N_s+s<m$), and
$N_{s-1}+r=1+\frac{s(s+1)}2+r=\beta(N_s)+r-1=\beta(m)$.
For (iii): $\beta(t)\le j$ follows from (ii) applied to $t\ge4$
($f(j)\ge t$), and the cases $t=3$ are direct. For the inequality,
write $s_j,s_t$ for the blocks of $j,t$ (with $j=2,3$ checked
directly: $t\le f(2)=3$ gives $t-\beta(t)=1=j-\beta(j)+1$; $t\le
f(3)=5$ gives $t-\beta(t)\le2=j-\beta(j)+1$). Note
$t-\beta(t)$ equals $s_t$ if $t$ starts its block and $s_t+1$
otherwise, and similarly for $j$. Since
$f(j)\le N_{s_j}+2s_j+3<N_{s_j+2}$ (as
$N_{s_j+2}=N_{s_j}+2s_j+5$), we have $s_t\le s_j+1$. If $j$ does not
start its block, $j-\beta(j)+1=s_j+2\ge t-\beta(t)$. If $j=N_{s_j}$
starts its block, $f(j)=j+s_j+1$ is the last index of block $s_j$,
so $s_t=s_j$ and $t-\beta(t)\le s_j+1=j-\beta(j)+1$. ∎

## Main induction

**Proposition.** For every $m\ge4$:
(a) $c_m(1)=\beta(m)$;
(b) for $2\le j<m$, with $s=m-j$,
$$c_j(s)=\begin{cases}\beta(j)+s-1,&m\le f(j),\\ m,&m>f(j).\end{cases}$$

Note $m\le f(j)$ iff $s\le j-\beta(j)+1$, in which case
$\beta(j)+s-1\le j$. We induct on $m$. The needed values in blocks
$<4$ are read off directly: $a(1),\dots,a(9)=1,2,3,4,9,6,5,8,15$, so
$c_2(1)=2$ (child $5$, value $9=3\cdot3$) and $c_3(1)=2$ (child $9$,
value $15=5\cdot3$), i.e. $b(2)=b(3)=3$. In block $m$ we prove
(b) for $j=m-1,m-2,\dots,2$ in that order (child times
$2^m-2^j+1$ increase as $j$ decreases), then (a). Thus when proving
the statement for a given $j$, all $c_{j'}(s')$ with $j'+s'<m$ are
known, as are those with $j'+s'=m$ and $j'>j$, and $c_{j'}(1)=
\beta(j')$ for $j'<m$.

Fix $j<m$, $s=m-j$, $T=2^m-2^j+1$, and let $\tau$ be the predicted
value of $c_j(s)$. By definition $c_j(s)$ is the smallest prime index
$t\ge2$ such that $p_jp_t$ has not occurred before $T$. We show
$p_jp_t$ occurred before $T$ for all $2\le t<\tau$, and $p_jp_\tau$
did not. Occurrences are constrained by Lemma 2. Two facts are used
repeatedly: the earlier multipliers of node $j$ are, by induction,
$\beta(j),\beta(j)+1,\dots,j$ (for $s'\le j-\beta(j)+1$) followed by
$f(j)+1,f(j)+2,\dots$ (for larger $s'$, where $c_j(s')=j+s'$); and if
$f(t)<j$ then $p_jp_t$ occurred at the child of node $t$ in block
$j$, namely $c_t(j-t)=j$ by induction (the case $j\ge4$; if $j\le3$
there is no such $t$, as $\beta(j)=2$), at time
$2^j-2^t+1\le2^{m-1}<T$.

*Case $m\le f(j)$:* $\tau=\beta(j)+s-1\le j$.
Let $t<\tau$. If $t<\beta(j)$ then $f(t)<j$ by Lemma 3(ii) (for
$j\ge4$; vacuous for $j\le3$), so $p_jp_t$ occurred before $T$ as
above. If $\beta(j)\le t<\tau$, then $t$ is an earlier multiplier of
node $j$, so $p_jp_t$ occurred at that earlier child.
For $t=\tau$: earlier multipliers of node $j$ are
$\beta(j),\dots,\tau-1$, not $\tau$. If $\tau<j$, an occurrence via
node $\tau$ would need $c_\tau(u)=j$ for some $u$; by induction this
requires either the second branch with $\tau+u=j$ and $j>f(\tau)$,
or the first branch with value $\le\tau<j$ (the only block $<4$
case, $c_2(1)=2$, is checked directly and is not $j>\tau=2$). But
$\tau\ge\beta(j)$ gives $f(\tau)\ge f(\beta(j))\ge j$ (Lemma 3(ii)
for $j\ge4$; $f(2)=3\ge j$ for $j\le3$), using that $f$ is
increasing. Children of node $\tau$ in block $m$ or later occur at
times $\ge2^m-2^\tau+1>T$. If $\tau=j$, only node $j$ can produce
$p_j^2$ (Lemma 2), and it has not yet. So $p_jp_\tau$ is unused
before $T$, and $c_j(s)=\tau$.

*Case $m>f(j)$:* $\tau=m$. Let $t<m$.
If $t<j$: either $t<\beta(j)$, handled as above, or
$\beta(j)\le t<j$, an earlier multiplier of node $j$ (note
$s>j-\beta(j)+1$ in this case, so all of $\beta(j),\dots,j$ already
occurred as multipliers). If $t=j$, likewise an earlier multiplier.
If $j<t<m$ and $t>f(j)$, then $t$ is an earlier second-branch
multiplier of node $j$. If $j<t\le f(j)$, consider node $t$ and
$u=j-\beta(t)+1\ge1$ (Lemma 3(iii)). Then $u\le t-\beta(t)+1$, so
$c_t(u)=\beta(t)+u-1=j$ by induction: the block is
$m'=t+u=t+j-\beta(t)+1\le f(j)+1\le m$ by Lemma 3(iii), and if
$m'=m$ this child of node $t$ precedes $T$ in the within-block
order since $t>j$. Its time is $<T$: if $m'<m$ it is at most
$2^{m'}\le2^{m-1}<T$, and if $m'=m$ it is $2^m-2^t+1<T$. Hence
$p_jp_t$ occurred before $T$.
For $t=m$: node $m$'s first child is at $2^m+1>T$, and earlier
multipliers of node $j$ are $\beta(j),\dots,j$ and
$f(j)+1,\dots,m-1$, not $m$. So $p_jp_m$ is unused before $T$, and
$c_j(s)=m$.

This proves (b). For (a), $T=2^m+1$ and $\tau=\beta(m)<m$. If
$t<\beta(m)$ then $f(t)<m$, so by (b) for this same $m$,
$c_t(m-t)=m$: $p_mp_t$ occurred at time $2^m-2^t+1<T$. If
$t=\beta(m)$, an occurrence via node $t$ in block $M=t+u$ would need
$c_t(u)=m$: in the first branch the value is $\le t<m$, and in the
second branch the value is $M$, so $M=m$, which requires $m>f(t)$,
contrary to $f(\beta(m))\ge m$; children of node $t$ in blocks
$M>m$ are after $T$ since their times are at least
$2^{m+1}-2^t+1>2^m+1$ (as $t<m$), and node $m$'s first child is $T$
itself. Hence $c_m(1)=\beta(m)$. ∎

The theorem follows: $b(m)=p_{\beta(m)}$ for $m\ge2$, and
$b(1)=a(3)/a(1)=3$. Reading $\beta$ block by block gives the stated
pattern. ∎

## Remarks on scope

This proves the boundary-ratio pattern only. It does not reprove
that $a$ is a permutation; that is not needed here, only
distinctness and Lemma 1, both proved above. Novelty is at the
"no earlier proof found" level; see novelty.md.
