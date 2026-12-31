# A composite cube dividing $a(n-1)$ in OEIS A025529

Date: 2026-12-31

## Statement

Let
$$
a(n)=H_n\operatorname{lcm}(1,\dots,n)
=\sum_{k=1}^{n}\frac{\operatorname{lcm}(1,\dots,n)}{k},
\qquad H_n=\sum_{k=1}^{n}\frac1k ,
$$
as in OEIS A025529; $a(n)$ is an integer. The entry records the
observation that the composite integers $n$ with $n\mid a(n-1)$
seem to be only the squares $n=p^2$ of primes $p>3$. We show
this is false, and identify the exact mechanism.

**Theorem.** For every prime $p>3$,
$$
p^3\mid a(p^3-1)\quad\Longleftrightarrow\quad v_p(H_{p-1})\ge3,
$$
where $v_p$ is the $p$-adic valuation, extended to rationals.

**Corollary (counterexample).** For $p=16843$ one has
$v_p(H_{p-1})=3$ (certificate below), so with
$n=p^3=4778134229107$, $n$ is composite, $n$ is not a prime
square, and $n\mid a(n-1)$. The same holds for any prime with
$v_p(H_{p-1})\ge3$, for instance $p=2124679$ (OEIS A088164
lists these two as the known such primes; only $p=16843$ is
verified in the certificate, which is all the corollary
needs).

This does not affect the main conjecture recorded in the same
entry, that $n>3$ and $n^2\mid a(n-1)$ force $n$ prime: for
$n=p^3$ that would require $v_p(a(p^3-1))\ge6$, far beyond the
value $3$ occurring here.

## Proof

Fix a prime $p>3$ and put $m=p^3-1$,
$L=\operatorname{lcm}(1,\dots,m)$. Then $v_p(L)=2$, since
$p^2\le m<p^3$; write $L=p^2M$ with $p\nmid M$. By definition
$$
a(m)=\sum_{k=1}^{m}\frac{L}{k}.
$$
Group the terms by $j=v_p(k)\in\{0,1,2\}$. Writing $k=p^ju$
with $p\nmid u$, the condition $k\le p^3-1$ is $u<p^{3-j}$, and
the group with given $j$ contributes
$$
p^{2-j}M\,S_{3-j},
\qquad
S_r:=\sum_{\substack{1\le u<p^r\\ p\nmid u}}\frac1u ,
$$
where each $S_r$ is a $p$-adic integer (all denominators are
prime to $p$). Thus
$$
a(p^3-1)=M H_{p-1}+pM S_2+p^2M S_3, \tag{1}
$$
since $S_1=H_{p-1}$.

**Lemma.** For $r\ge2$, $v_p(S_r)\ge r$.

Indeed, pair each $u$ in the sum with $p^r-u$, which also
satisfies $1\le p^r-u<p^r$ and $p\nmid p^r-u$; there are no
fixed points of this pairing since $p$ is odd. Each pair
contributes
$$
\frac1u+\frac1{p^r-u}=\frac{p^r}{u(p^r-u)},
$$
of $p$-adic valuation at least $r$, the denominator being
prime to $p$. Summing the pairs gives $v_p(S_r)\ge r$.

Applying the lemma in (1): $v_p(pMS_2)\ge1+2=3$ and
$v_p(p^2MS_3)\ge2+3=5$, using $p\nmid M$. Hence
$$
a(p^3-1)\equiv M H_{p-1}\pmod{p^3}
$$
in the ring of $p$-adic integers, and since $M$ is a $p$-adic
unit,
$$
v_p(a(p^3-1))\ge3\iff v_p(H_{p-1})\ge3,
$$
which is the theorem. (In fact the valuation is exact in the
two cases of interest. If $v_p(H_{p-1})=2$ then
$v_p(a(p^3-1))=2$, since the other two terms in (1) have
valuation at least $3$. If $v_p(H_{p-1})=3$ then
$v_p(a(p^3-1))=3$: this uses the strengthening
$v_p(S_2)\ge3$ for $p>3$, so that $v_p(pMS_2)\ge4$. To see
the strengthening, write the terms of $S_2$ as $1/(a+bp)$
with $1\le a\le p-1$, $0\le b\le p-1$, and expand
$1/(a+bp)=\sum_{k\ge0}(-bp)^k/a^{k+1}$ in $\mathbf Z_p$.
Summing over $b$ and then over $a$: the $k=0$ part is
$pH_{p-1}$, of valuation at least $3$ since
$v_p(H_{p-1})\ge2$ for $p>3$ (proved in the remark below);
the $k=1$ part is $-\frac{p^2(p-1)}2\sum_a a^{-2}$, and
$\sum_a a^{-2}\equiv\sum_a a^2\equiv0\pmod p$; the $k=2$
part has a factor $p^3$; and every part with $k\ge3$ has
valuation at least $k\ge3$. Hence $v_p(S_2)\ge3$.)

Two remarks place this next to the recorded observation.
First, the same grouping with $m=p^2-1$ gives
$a(p^2-1)=MH_{p-1}+pMS_2$ with $v_p(L)=1$ there, so
$p^2\mid a(p^2-1)$ if and only if $v_p(H_{p-1})\ge2$, which
holds for every prime $p>3$: pairing $u$ with $p-u$ gives
$H_{p-1}=\sum_{u<p/2}p/(u(p-u))$, and modulo $p^2$ this is
$-p\sum_{u<p/2}u^{-2}\equiv-\frac p2\sum_{u=1}^{p-1}u^{-2}
\equiv-\frac p2\sum_{u=1}^{p-1}u^2=0\pmod{p^2}$, since
$\sum_{u=1}^{p-1}u^2=(p-1)p(2p-1)/6$ is divisible by $p$ for
$p>3$. This is the prime-square family in the observation.
Second, the cube case needs one more power of $p$ in
$H_{p-1}$, which fails for most primes but holds for
$p=16843$; searches below $3000$ cannot see it, since the
smallest such prime is $16843$ and the smallest resulting
composite is $16843^3\approx4.8\times10^{12}$.

## Certificate

`certificate.py` checks, in exact integer arithmetic:

1. $16843$ is prime, by trial division.
2. $\sum_{u=1}^{p-1}u^{-1}\equiv0\pmod{p^3}$ for $p=16843$,
   with inverses taken modulo $p^3$; this sum is the image of
   $H_{p-1}$ in $\mathbf Z/p^3$, so it shows
   $v_p(H_{p-1})\ge3$. The same sum modulo $p^4$ is nonzero,
   so $v_p(H_{p-1})=3$ exactly.
3. Sanity checks of the mechanism at small primes by direct
   computation: for primes $5\le p\le13$,
   $v_p(a(p^2-1))=2$ and $v_p(a(p^3-1))=2$ (so $p^2\mid
   a(p^2-1)$ but $p^3\nmid a(p^3-1)$, matching
   $v_p(H_{p-1})=2$ there), and $a(24)\equiv0\pmod{25}$,
   $a(124)\equiv50\pmod{125}$.

The proof itself needs only item 2; item 3 is a consistency
check, not part of the argument.

## References

[1] OEIS A025529, definition of $a(n)$ and the comments quoted
above (revision dated 2026-12-22).

[2] OEIS A088164, primes $p$ with $v_p(H_{p-1})\ge3$,
equivalently $\binom{2p-1}{p-1}\equiv1\pmod{p^4}$; known
terms $16843$, $2124679$.
