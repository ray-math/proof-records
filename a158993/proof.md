# Completeness of the OEIS A158993 list

Author: Hoechang Ray Kim
Date: 30 December 2026

## Theorem

Let $m$ be a positive integer with decimal digits $d_1,\dots,d_L$ (with
multiplicity), all nonzero, each dividing $m$, and

$$m=\varphi(m/d_1)+\cdots+\varphi(m/d_L).$$

Then $m$ is one of the following 15 values:

$$1,\ 211896,\ 61341696,\ 141732864,\ 219483432,\ 1423392768,\
4844814336,\ 16484622336,\ 23362267824,\ 28193299344,\
169699442688,\ 993338339328,\ 2344883866416,\ 8829641374848,\
423732883488768.$$

These are the terms of OEIS A158993. The proof is a human argument reducing
to a finite enumeration, plus an exact-arithmetic computational certificate
(`enumerate.cpp`, independently reimplemented in `verify.py`). It is not a
Lean formalization.

## Prior work and novelty scope

The OEIS entry (A158993, comments by Max Alekseyev, 7 July 2026) already
records that a term $m>1$ is even and coprime to $5$, that the radical
$r=\operatorname{rad}(m)$ is restricted to 24 values, and that there are no
further terms below $10^{40}$, so the list is "likely complete"; finiteness
there is stated only heuristically. The contribution here is to close the
gap: a digit-length bound $L\le 34$ (so $m<10^{34}$) together with a
reproduced exhaustive enumeration over the possible radicals. Novelty is at
the level of "no proof of completeness found" in the sources checked on
30 December 2026 (see `novelty.md`); no priority claim beyond that is made.

## Proof

$m=1$ satisfies the equation ($\varphi(1)=1$), and a single digit $m>1$
does not, since then the right side is $\varphi(1)=1$. Henceforth $m>1$ has
$L\ge2$ digits.

**Step 1: $m$ is even, $5\nmid m$, no digit is $0$ or $5$.**
If $m$ is odd, each $m/d_i$ is odd and $>1$ (as $d_i\le9<m$), so each
$\varphi(m/d_i)$ is even and the sum is even, a contradiction. Thus $m$ is
even. If also $5\mid m$ then $10\mid m$, so the last digit is $0$, excluded.
Hence $5\nmid m$, and digit $5$ is impossible since every digit divides $m$.

**Step 2: a Diophantine identity.**
Write $r=\operatorname{rad}(m)$ and $A=\prod_{q\mid m}(1-1/q)=\varphi(r)/r$.
For each digit $d=d_i$,

$$\frac{\varphi(m/d)}{m}=\frac1d\prod_{q\mid m/d}\Bigl(1-\frac1q\Bigr)
=\frac{A}{D}$$

where, with $S=\{q\mid m : q\nmid m/d\}$ (so $v_q(d)=v_q(m)$),
$1/D=(1/d)\prod_{q\in S} q/(q-1)$. Checking the possible digits
$d\in\{1,2,3,4,6,7,8,9\}$ and the possible sets $S$ (for instance
$d=6$, $S\subseteq\{2,3\}$ gives $D\in\{6,3,4,2\}$; $d=9$, $S\subseteq\{3\}$
gives $D\in\{9,6\}$) shows

$$D\in\{1,2,3,4,6,7,8,9\}.$$

Summing over the digits and dividing by $m$ gives

$$\frac{r}{\varphi(r)}=\sum_{i=1}^{L}\frac1{D_i},\qquad
D_i\in\{1,2,3,4,6,7,8,9\}, \tag{1}$$

so the denominator of $r/\varphi(r)=\prod_{q\mid r} q/(q-1)$ in lowest terms
divides $\operatorname{lcm}(1,2,3,4,6,7,8,9)=504=2^3\cdot3^2\cdot7$.

**Step 3: closure and budgets.**
Let $q>7$ be a prime divisor of $m$. Then $q\nmid d_i$ for every digit, so
$q\mid m/d_i$ and $q-1\mid\varphi(m/d_i)$ for every $i$; summing,
$q-1\mid m$. Hence every prime factor of $q-1$ divides $r$.

From Step 2, writing $v_\ell$ for $\ell$-adic valuation, the exponent of a
prime $\ell$ in the reduced denominator of $\prod q/(q-1)$ is
$\max(\sum_{q\mid r} v_\ell(q-1)-1,0)$ if $\ell\mid r$ and
$\sum_{q\mid r} v_\ell(q-1)$ if $\ell\nmid r$ (with $v_\ell(1)=0$ for $q=2$).
Since this denominator divides $504$, and using closure to handle the cases
$3\nmid r$ and $7\nmid r$ (if $3\mid q-1$ for some prime divisor $q>7$ then
$3\mid r$; the only other contribution is $v_3(7-1)=1$; similarly for $7$),
we get the budgets

$$\sum_{q\mid r} v_2(q-1)\le4,\quad
\sum_{q\mid r} v_3(q-1)\le3,\quad
\sum_{q\mid r} v_7(q-1)\le2,\quad
\sum_{q\mid r} v_\ell(q-1)\le1\ \ (\ell>7). \tag{2}$$

Each odd prime divisor contributes at least $1$ to the first sum, so $r$
has at most four odd prime factors.

**Step 4: the possible radicals.**
The budgets (2) and closure determine $r$ by a finite search: start from
$\{2\}\cup(\{3,7\}\cap r)$ and adjoin primes $q>7$ in increasing order;
closure forces the prime factors of $q-1$ to lie in the current set, and
(2) bounds the exponent of each such prime in $q-1$ (at most $4,3,2,1$ for
$2,3,7,\ell>7$ respectively), so only finitely many candidates $q$ arise at
each step, and the depth is at most four odd primes. The search
(`verify.py`, function `dfs`, pruning by the monotone budgets (2)) returns
exactly 25 radicals:

$$\begin{aligned}
&2,\ 6,\ 14,\ 34,\ 42,\ 78,\ 114,\ 222,\ 406,\ 438,\ 546,\ 654,\ 798,\
&1218,\ 1482,\ 1554,\ 1806,\ 2758,\ 5334,\ 6162,\ 8274,\ 23954,\ 26106,\
&37086,\ 49506,
\end{aligned}$$

the 24 values recorded in the OEIS comment, plus $r=2$. For these,
$r/\varphi(r)\le 91/24$, attained at $r=546$.

**Step 5: digit bound and enumeration.**
By (1), $r/\varphi(r)=\sum 1/D_i\ge L/9$, so
$L\le 9\cdot 91/24 = 34.125$, i.e. $L\le34$ and $m<10^{34}$.

It remains to test every $m<10^{34}$ whose prime factors lie in one of the
25 radicals: $3{,}919{,}356$ candidates in total (exponents allowed to be
zero, so candidates may repeat across radicals). `enumerate.cpp` tests the
defining equation directly in exact integer arithmetic
(`unsigned __int128`; all intermediate values are below $2^{127}$), computing
$\varphi(m/d)$ from the exponent vector. It finds exactly the 15 values in
the theorem. `verify.py` independently reimplements the radical search and
the enumeration (with $\varphi$ computed as $n\prod_{p\mid n}(1-1/p)$),
obtains the same $3{,}919{,}356$ candidates and the same 15 values, and
additionally brute-forces all $m\le3{,}000{,}000$ from the definition,
finding only $1$ and $211896$. ∎

## Verification level

Human argument (Steps 1–3 and the search design in Step 4) plus
computational certificate (Step 4 search and Step 5 enumeration, two
independent implementations agreeing). No Lean formalization.
