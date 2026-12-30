# A supercongruence for OEIS A307091

Date: 2026-12-30

## Statement

Let
$$
a(n)=\sum_{k=0}^{\lfloor n/2\rfloor}(-1)^k\binom{n}{2k}^{2}
\qquad(n\ge 0),
$$
the sequence OEIS A307091. We prove the conjecture recorded in that
entry:

**Theorem.** For every prime $p\ge 3$ and all positive integers $n,r$,
$$
a(np^{r})\equiv a(np^{r-1})\pmod{p^{2r}}.
$$

In fact we prove the stronger one-step estimate
$$
v_p\bigl(a(pT)-a(T)\bigr)\ge 2v_p(T)+2
\qquad(p\ge3\text{ prime},\ T\ge1), \tag{*}
$$
where $v_p$ is the $p$-adic valuation. The theorem follows by taking
$T=np^{r-1}$, so that $v_p(T)\ge r-1$.

## Reduction to a binomial lemma

Split the sum defining $a(pT)$ according to whether $p\mid k$.

*Terms with $p\nmid k$.* Then $k\ge1$ and
$$
\binom{pT}{2k}=\frac{pT}{2k}\binom{pT-1}{2k-1}.
$$
Since $p$ is odd and $p\nmid k$, $v_p(2k)=0$, so
$v_p\bigl(\binom{pT}{2k}\bigr)\ge 1+v_p(T)$ and the squared term in
$a(pT)$ has valuation at least $2+2v_p(T)$.

*Terms with $p\mid k$.* Write $k=pk'$. Since $p$ is odd,
$(-1)^{pk'}=(-1)^{k'}$, and $2pk'\le pT$ if and only if $2k'\le T$;
these terms are in bijection with the terms of $a(T)$. It therefore
suffices to prove the following lemma, applied with $U=2k'$.

**Lemma 1.** Let $p\ge3$ be prime, $T\ge1$, and $0\le U\le T$. Then
$$
v_p\!\left(\binom{pT}{pU}^{2}-\binom{T}{U}^{2}\right)\ge 2v_p(T)+2.
$$

## Proof of Lemma 1

For $U=0$ or $U=T$ both binomial coefficients equal $1$ and there is
nothing to prove. Assume $0<U<T$ and put
$$
A=\binom{pT}{pU},\qquad B=\binom{T}{U},\qquad D=T-U.
$$
Grouping the factors divisible by $p$ in the factorials gives
$$
\frac{A}{B}
=\frac{\prod_{s\le pT,\,p\nmid s}s}
       {\prod_{s\le pU,\,p\nmid s}s\;\prod_{s\le pD,\,p\nmid s}s}
=\prod_{\substack{1\le s\le pU\\ p\nmid s}}\left(1+\frac{pD}{s}\right)
=: \Pi, \tag{1}
$$
since the factors $s+pD$ with $s\le pU$, $p\nmid s$, are exactly the
integers in $(pD,pT]$ not divisible by $p$. In particular
$\Pi\equiv1\pmod p$, so $\Pi+1\equiv2\pmod p$ is a $p$-adic unit and
$$
v_p(A+B)=v_p(B),\qquad
v_p(A^{2}-B^{2})=2v_p(B)+v_p(\Pi-1). \tag{2}
$$
We also use, for $0<U<T$,
$$
v_p(B)\ge v_p(T)-v_p(U),\qquad v_p(B)\ge v_p(T)-v_p(D), \tag{3}
$$
from $B=\frac{T}{U}\binom{T-1}{U-1}=\frac{T}{D}\binom{T-1}{D-1}$.

### The case $p\ge5$

We use the classical binomial supercongruence (see reference [1],
equation (23)): for prime $p\ge5$ and $0<U<T$,
$$
v_p(A-B)\ge 3+v_p(T)+v_p(U)+v_p(D). \tag{4}
$$
Hence, using $v_p(A+B)=v_p(B)$,
$$
v_p(A^{2}-B^{2})\ge 3+v_p(T)+v_p(U)+v_p(D)+v_p(B),
$$
and it suffices to show $1+v_p(U)+v_p(D)+v_p(B)\ge v_p(T)$.
If $v_p(U)\ne v_p(D)$ then $v_p(T)=\min(v_p(U),v_p(D))\le
v_p(U)+v_p(D)$. If $v_p(U)=v_p(D)$, then by (3),
$1+v_p(U)+v_p(D)+v_p(B)\ge1+v_p(D)+v_p(T)\ge v_p(T)$. This proves
Lemma 1 for $p\ge5$.

### The case $p=3$: harmonic sums

From now on $p=3$. By (2) it suffices to bound $v_3(\Pi-1)$, where
$\Pi$ is as in (1) with $p=3$. Taking the $3$-adic logarithm,
$$
\log\Pi=\sum_{m\ge1}(-1)^{m+1}\frac{(3D)^{m}}{m}\,H_m(U),
\qquad
H_m(U):=\sum_{\substack{1\le s\le 3U\\ 3\nmid s}}s^{-m}. \tag{5}
$$

**Lemma 2.** Let $\alpha=v_3(U)$. For every $m\ge1$,
$$
v_3\bigl(H_m(U)\bigr)\ge
\begin{cases}
\alpha, & m\ \text{even},\\
1+2\alpha, & m\ \text{odd}.
\end{cases}
$$

*Proof of Lemma 2.* Write $U=3^{\alpha}U'$ with $3\nmid U'$ and
$M=3^{\alpha+1}$. For $e\ge1$ let
$$
R_e^{(\alpha)}=\sum_{\substack{1\le r<M\\ 3\nmid r}}r^{-e}\in\mathbf Z_3.
$$

*Step 1: $v_3(R_e^{(\alpha)})\ge\alpha$ for $e$ even.*
For $\alpha=0$, $R_e^{(0)}=1+2^{-e}$ has valuation $0$ when $e$ is
even. For $\alpha\ge1$, group the units modulo $M=3^{\alpha+1}$ by
their residue modulo $3^{\alpha}$: each unit $r<3^{\alpha}$ lifts to
$r$, $r+3^{\alpha}$, $r+2\cdot3^{\alpha}$, and
$$
\sum_{c=0}^{2}(r+c3^{\alpha})^{-e}
=3r^{-e}+\sum_{t\ge1}\binom{-e}{t}\Bigl(\frac{3^{\alpha}}{r}\Bigr)^{t}
(1+2^{t}),
$$
where $\binom{-e}{t}$ is an integer. The $t=1$ term is
$-e\,3^{\alpha+1}/r$, of valuation $\ge\alpha+1$; the terms with
$t\ge2$ have valuation $\ge\alpha t\ge\alpha+1$ (for $\alpha=1$,
$t=2$ gives valuation $\ge2=\alpha+1$). Hence
$$
R_e^{(\alpha)}=3R_e^{(\alpha-1)}+O\!\left(3^{\alpha+1}\right),
$$
and induction on $\alpha$ gives $v_3(R_e^{(\alpha)})\ge\alpha$ for
$e$ even.

*Step 2: the even case of Lemma 2.* Every unit $s\le3U=MU'$ writes
uniquely as $s=r+Mj$ with $r$ a unit modulo $M$, $1\le r<M$, and
$0\le j<U'$. Since $(r+Mj)^{-e}=r^{-e}+O(3^{\alpha+1})$,
$$
H_e(U)=U'R_e^{(\alpha)}+O\!\left(3^{\alpha+1}\right),
$$
so $v_3(H_e(U))\ge\alpha$ for $e$ even, by Step 1.

*Step 3: the odd case.* Pair each unit $s$ with $1\le s<3U$ with
$3U-s$, which is again a unit; there is no fixed point, since
$s=3U/2$ would be divisible by $3$ or non-integral. Let
$\mathcal P$ contain one element from each pair. For $e$ even,
$(3U-s)^{-e}-s^{-e}=s^{-e}\bigl[(1-3U/s)^{-e}-1\bigr]$ has valuation
$\ge\alpha+1$, so
$$
H_e(U)=2\sum_{s\in\mathcal P}s^{-e}+O\!\left(3^{\alpha+1}\right),
\qquad\text{hence}\qquad
v_3\Bigl(\sum_{s\in\mathcal P}s^{-e}\Bigr)\ge\alpha
\quad(e\ \text{even}) \tag{6}
$$
by Step 2. Now let $m$ be odd. For $s\in\mathcal P$,
$$
s^{-m}+(3U-s)^{-m}
=-s^{-m}\sum_{t\ge1}\binom{m+t-1}{t}\Bigl(\frac{3U}{s}\Bigr)^{t},
$$
so
$$
H_m(U)=-\sum_{t\ge1}\binom{m+t-1}{t}(3U)^{t}
\sum_{s\in\mathcal P}s^{-m-t}. \tag{7}
$$
The $t=1$ term has valuation
$\ge v_3(m)+(1+\alpha)+\alpha\ge1+2\alpha$ by (6) with $e=m+1$ even.
Each term with $t\ge2$ has valuation $\ge t(1+\alpha)\ge2+2\alpha$,
since $\binom{m+t-1}{t}$ is an integer and
$\sum_{s\in\mathcal P}s^{-m-t}\in\mathbf Z_3$. Thus
$v_3(H_m(U))\ge1+2\alpha$ for $m$ odd. $\square$

*End of the case $p=3$.* We show
$$
v_3(\Pi-1)\ge 2+v_3(U)+v_3(D)+\min\bigl(v_3(U),v_3(D)\bigr). \tag{8}
$$
By (5) and Lemma 2, the $m$-th term of $\log\Pi$ has valuation at
least $m(1+v_3(D))-v_3(m)+h_m$, where $h_m=\alpha$ for $m$ even and
$h_m=1+2\alpha$ for $m$ odd, with $\alpha=v_3(U)$. Writing
$\tau=2+v_3(U)+v_3(D)+\min(v_3(U),v_3(D))$:

- $m=1$: the bound is $1+v_3(D)+1+2v_3(U)=2+v_3(D)+2v_3(U)\ge\tau$,
  since $v_3(U)\ge\min(v_3(U),v_3(D))$;
- $m=2$: the bound is $2+2v_3(D)+v_3(U)\ge\tau$, since
  $v_3(D)\ge\min(v_3(U),v_3(D))$;
- $m\ge3$ odd: the bound exceeds $\tau$ by at least
  $(m-1-v_3(m))+(m-1)v_3(D)+v_3(U)-\min(v_3(U),v_3(D))\ge1$,
  using $m-1-v_3(m)\ge1$ for odd $m\ge3$;
- $m\ge4$ even: the bound exceeds $\tau$ by at least
  $(m-2-v_3(m))+(m-1)v_3(D)-\min(v_3(U),v_3(D))\ge0$,
  using $m-2-v_3(m)\ge2$ for even $m\ge4$ and
  $\min(v_3(U),v_3(D))\le v_3(D)$.

Thus $v_3(\log\Pi)\ge\tau\ge2$, and since
$\Pi-1=\log\Pi\cdot\bigl(1+\frac{\log\Pi}{2}+\cdots\bigr)$ with the
bracket a $3$-adic unit, $v_3(\Pi-1)=v_3(\log\Pi)\ge\tau$, proving
(8).

Finally, by (2) and (8),
$v_3(A^{2}-B^{2})\ge2v_3(B)+2+v_3(U)+v_3(D)+\min(v_3(U),v_3(D))$.
If $v_3(U)<v_3(D)$ then $v_3(T)=v_3(U)$ and the right side is at
least $2+2v_3(T)+v_3(D)$. If $v_3(D)<v_3(U)$ then $v_3(T)=v_3(D)$ and
the right side is at least $2+v_3(U)+2v_3(T)$. If
$v_3(U)=v_3(D)=\alpha$ then $v_3(B)\ge v_3(T)-\alpha$ by (3), and the
right side is at least $2v_3(T)+2+\alpha$. In all cases
$v_3(A^{2}-B^{2})\ge2v_3(T)+2$, proving Lemma 1 for $p=3$. $\square$

## Completion

By the splitting at the start, every term of $a(pT)-a(T)$ — the
off-grid terms of $a(pT)$ and the differences of corresponding
on-grid terms — has valuation at least $2v_p(T)+2$. This is $(*)$,
and the theorem follows as indicated. $\square$

## References

[1] arXiv:1409.3820, equation (23) (classical binomial
supercongruence for primes $p\ge5$, in the refined form
$\binom{pT}{pU}\equiv\binom{T}{U}\pmod{p^{t}}$ with
$t=3+v_p(TU(T-U))$).

[2] OEIS A307091, https://oeis.org/A307091 (definition, initial
terms, and the conjecture proved above).
