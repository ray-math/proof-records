# Liu Conjecture 6.1, B branch — Paper Proof Attempt

Conclusion first: I reduced the whole thing to 3 explicit truncated-sum identities, and those 3 are not yet proved.
The remaining steps (band decomposition, expansions, collapse) are closed. The identities were checked numerically for $p\le 43$.

## Goal

$p\ge5$ prime, $n\ge1$,
$$u_n=\sum_k(-1)^k3^{\,n-3k}\binom{n}{3k}\binom{3k}{2k}\binom{2k}{k},\qquad
u_{np}\equiv u_n+\tfrac32p^2n^2u_{n-1}\Bigl(\frac p3\Bigr)B_{p-2}\Bigl(\tfrac13\Bigr)\pmod{p^3}.$$
Using $S:=\sum_{j=1}^{p-1}\binom{2j}{j}/j^2\equiv\frac12(\frac p3)B_{p-2}(1/3)\pmod p$ from Liu Lemma 3.2,
the goal is equivalent to $u_{np}-u_n\equiv 3p^2n^2u_{n-1}S\pmod{p^3}$.
Unlike the C case (Theorem 2.2), for B the off-diagonal terms produce only one factor of $p$, so cancellation is needed.

## Reduction for each $k$ (core structure)

Setting $T(N,K)=(-1)^K3^{N-3K}N!/((N-3K)!(K!)^3)$, we have $u_N=\sum_KT(N,K)$.
Split as $K=kp+t\ (0\le t<p)$, $a=n-3k\ge0$. Claim:
$$\sum_{t=0}^{p-1}T(np,kp+t)\equiv T(n,k)+p^2\,an\,T(n,k)S\pmod{p^3}\tag{*}$$
Once this holds, summation is easy: since $aT(n,k)=3nT(n-1,k)$ (both sides 0 if $a=0$),
$\sum_k anT(n,k)=3n^2u_{n-1}$, and the goal follows.

Setting $R_t=T(np,kp+t)/T(n,k)\in\mathbb Z_{(p)}$,
the bands split according to $v_p(R_t)=a+v_p(a!)-v_p((ap-3t)!)$.

- $t=0$: $v_p=0$ (diagonal term)
- $0<3t<p$: $v_p=1+v_p(a)$ (band I)
- $p<3t<2p$: $v_p=2+v_p(a)+v_p(a-1)$ (band II; terms exist only when $a\ge2$)
- $3t>2p$: $v_p\ge3$, discarded mod $p^3$.

## Expansions (the completed part of the proof)

Diagonal term: writing it as a product of binomial ratios, by Jacobsthal–Kazandzidis
($\binom{mp}{m'p}/\binom{m}{m'}\equiv1\pmod{p^{3+v_p(mm'(m-m'))}}$, Gorodetsky Lemma 4.1),
$R_0\equiv3^{(p-1)a}\pmod{p^3}$.

Band I: let $U(m)$ be $m!$ with the $p$ factors removed, and
$G(m,r)=U(mp+r)/(U(m)r!)$ ($0\le r<p$); then by block-product expansion and
Wolstenholme $H_{p-1}\equiv0\pmod{p^2}$,
$G(m,r)\equiv(-1)^m[1+p(-mw+mH_r)]\pmod{p^2}$ ($w$ is the Wilson quotient).
Inserting this into the unit part of $R_t$ and combining with the expansion of $(p-3t)!$, $w$ cancels, and
when $p\nmid a$, for $c_t:=(3t)!/(t!^3 27^t)$,
$$R_t\equiv-\frac{pa\,c_t}{3t}\Bigl[1+p\bigl(aq_1-aH_{3t-1}-3kH_t\bigr)\Bigr]\pmod{p^3},$$
where $Q=(3^{p-1}-1)/p$, $q_1\equiv Q\pmod p$.
In general, $R_t/p^{1+v_p(a)}\equiv-(a/p^{v_p(a)})c_t/(3t)\pmod p$.

Band II: computing only the unit part mod $p$ (when $p\nmid a(a-1)$; otherwise the contribution is 0),
$$R_t\equiv-p^2a(a-1)\frac{3^{-3t}(3t-p-1)!}{(t!)^3}\pmod{p^3}.$$

Case split: if $a=0$, only the diagonal term remains, and Jacobsthal finishes it.
If $v_p(a)\ge2$, everything ends at $1\bmod p^3$ and the right-hand side $anS\equiv0$.
If $v_p(a)=1$, the $p^2$ coefficient $a'q_1$ of the diagonal term ($a=pa'$) and the band I sum
$-a'\sum_{3t<p}c_t/(3t)$ must cancel, and this is the same as the mod $p$ part of (A) below.

In the main case $p\nmid a$, setting $m=\lfloor p/3\rfloor$,
$L=\sum_{t=1}^{m}c_t/(3t)$, $\ell=(L-Q)/p\bmod p$,
$H_2=\sum_{p/3<t<2p/3}-3^{-3t}(3t-p-1)!/(t!)^3\bmod p$,
combining the expansions above, the $p^2$ coefficient $E$ in $(*)$ becomes
$$\frac{E}{a}=\Bigl[-\ell-\frac{q_1^2}{2}-H_2\Bigr]
+a\Bigl[\sum_{t=1}^{m}\frac{c_tH_{3t-1}}{3t}+H_2-\frac{q_1^2}{2}\Bigr]
+3k\sum_{t=1}^{m}\frac{c_tH_t}{3t}\pmod p$$
(The $q_2$ term of the diagonal term cancels against the expansion of $L$.)

## The sticking point: 3 truncated-sum identities

If the following hold, $(*)$ is complete. They are not yet proved.

- (A) $L\equiv Q\pmod p$, more precisely $\ell+H_2+q_1^2/2\equiv0\pmod p$
  (i.e. $L\equiv Q-p(H_2+q_1^2/2)\pmod{p^2}$)
- (B) $\displaystyle\sum_{t=1}^{m}\frac{c_tH_t}{3t}\equiv S\pmod p$
- (C) $\displaystyle\sum_{t=1}^{m}\frac{c_tH_{3t-1}}{3t}+H_2-\frac{q_1^2}{2}\equiv S\pmod p$

Note that if $t$ is extended to $p-1$, the band II contribution merges with $H_2$, and
(A) takes the form $\sum_{t=1}^{p-1}c_t/(3t)\equiv Q-\frac p2q_1^2\pmod{p^2}$
($\approx p^{-1}\log_p3$), and (C) the form
$\sum_{t=1}^{p-1}c_tH_{3t-1}/(3t)-q_1^2/2\equiv S$.
That is, all three are harmonically weighted congruences for truncated sums of ${}_2F_1(1/3,2/3;1;\cdot)$, and
they do not follow immediately from Liu Lemmas 3.2·3.3 alone. This is the place to approach with $p$-adic Gamma expansions or
Sun–Mao-style harmonic sum methods.

Numerical check (2026-12-29, direct computation): (A)(B)(C) all hold for $p=5,7,\dots,43$.
$(*)$ itself was also confirmed to hold in the range $p\le23$, $n\le12$.

## Probability of success

The probability that the identities themselves are true is very high numerically. Since all that remains is proving (A)(B)(C),
I put the probability of completing the B branch at about 65%. From the Cartier operator viewpoint, the same sticking point
appears as $\mathrm{typ}(\Delta_1)\equiv3pS\pmod{p^2}$,
$\mathrm{typ}(\Delta_1^2)\equiv6S\Lambda\pmod p$
($\Lambda=3-x^2/y-y^2/x-1/(xy)$, $\Delta_1=(\Lambda^p-\Lambda(x^p,y^p))/p$), and
that route might be shorter.
