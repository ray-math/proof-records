# The $m\ge 4$ case of the Bala congruences for A361883/A361886

## Theorem

For an integer $K\ge 1$ (in particular $K=1,2$), $\varepsilon=\pm1$, $m\ge4$, a prime $p\ge5$,
and $n,r\ge1$, put
$$
F(N)=\frac1N\sum_{k=0}^{KN}\varepsilon^k (N+2k)\binom{N+k-1}{k}^{m}.
$$
Then
$$
v_p\bigl(F(np^r)-F(np^{r-1})\bigr)\ge 3r,
\qquad\text{i.e.}\qquad
F(np^r)\equiv F(np^{r-1})\pmod{p^{3r}}
$$
(the congruence is interpreted via the $p$-adic valuation).

There are two key points. Terms with $p\nmid k$ are already divisible by
$p^{3r}$ term by term, since $m\ge4$, and terms with $p\mid k$ are compared
term by term with the terms at the lower level using Jacobsthal's congruence.
The trick is that the weight $(N+2k)/N$ is exactly the same at the two levels.

## Lemma 1 (Jacobsthal, ratio form)

If $p\ge5$ and $a>b>0$, then
$$
v_p\!\left(\frac{\binom{pa}{pb}}{\binom{a}{b}}-1\right)
\ge 3+v_p\bigl(ab(a-b)\bigr).
$$
This is Jacobsthal's strengthening of Ljunggren's classical result
$\binom{pa}{pb}\equiv\binom{a}{b}\pmod{p^3}$ (see the historical discussion
near equation (4) in [1]).
The plain $\bmod p^3$ form is not enough; the extra gain of
$v_p(ab(a-b))$ is genuinely used below.

## Lemma 2 (valuation of a term)

For $k\ge1$,
$$
\binom{N+k-1}{k}=\frac{N}{k}\binom{N+k-1}{k-1},
$$
so $v_p\binom{N+k-1}{k}\ge v_p(N)-v_p(k)$.

## Proof

Put $N=np^r$ and $A=np^{r-1}$ (so $N=pA$). Split the sum for $F(N)$ according
to whether $p\nmid k$ or $p\mid k$.

### 1. Terms with $p\nmid k$

For $k\ge1$ with $p\nmid k$, the term is $\varepsilon^k\frac{N+2k}{N}\binom{N+k-1}{k}^m$.
Put $s_0=v_p(N)\ge r$. Then $N+2k$ is a $p$-adic unit ($v_p(N)\ge1$ and $p\nmid2k$),
and by Lemma 2, $v_p\binom{N+k-1}{k}\ge s_0$. Hence the valuation of this term is at least
$$
-s_0+ms_0=(m-1)s_0\ge 3r
$$
(using $m\ge4$). That is, all such terms vanish $\bmod p^{3r}$.
(For $m=3$ one only gets $(m-1)s_0=2s_0$, so termwise vanishing fails and
additional cancellation, such as the vanishing of a reciprocal-square sum, is needed.)

### 2. Terms with $p\mid k$: termwise comparison with the lower level

Write $k=pt$, so $0\le t\le KA$, and since $p$ is odd,
$\varepsilon^{pt}=\varepsilon^t$. The $t=0$ term is $1$ on both sides.
For $t\ge1$, the weight is
$$
\frac{N+2k}{N}=\frac{pA+2pt}{pA}=\frac{A+2t}{A},
$$
exactly the weight of the $t$-th term of $F(A)$, so it suffices to show
$$
v_p\!\left(\frac{A+2t}{A}\bigl(X^m-Y^m\bigr)\right)\ge 3r,
\qquad
X=\binom{pA+pt-1}{pt},\quad Y=\binom{A+t-1}{t}.
$$
Put $M=A+t$, $s=v_p(A)\ge r-1$, and $v=v_p(t)$.

First estimate $X-Y$. From the identities
$$
X=\frac{A}{M}\binom{pM}{pt},\qquad Y=\frac{A}{M}\binom{M}{t}
$$
(e.g. $\binom{pM-1}{pt}=\frac{pM-pt}{pM}\binom{pM}{pt}=\frac{A}{M}\binom{pM}{pt}$)
and Lemma 1 (with $a=M$, $b=t$, $a-b=A$),
$$
v_p\!\left(\binom{pM}{pt}-\binom{M}{t}\right)
\ge v_p\!\binom{M}{t}+3+v_p(M)+v+s.
$$
Since $\binom{M}{t}=\frac{M}{A}Y$, we have $v_p\binom{M}{t}=v_p(M)-s+v_p(Y)$,
and adding $v_p(A/M)=s-v_p(M)$ gives
$$
v_p(X-Y)\ge 3+s+v+v_p(M)+v_p(Y). \tag{$\star$}
$$

Next estimate the remaining factors. From the variants of Lemma 2,
$X=\frac{A}{t}\binom{pM-1}{pt-1}$ and $Y=\frac{A}{t}\binom{M-1}{t-1}$, we get
$v_p(X),v_p(Y)\ge\max(0,s-v)$, and therefore
$$
v_p\!\left(\frac{X^m-Y^m}{X-Y}\right)
=v_p\!\left(\sum_{i=0}^{m-1}X^{m-1-i}Y^i\right)
\ge (m-1)\max(0,s-v)
$$
(if $X=Y$, the difference itself is $0$). Also
$v_p\bigl(\frac{A+2t}{A}\bigr)\ge\min(0,v-s)$, with equality if $v<s$.

**Case $v<s$.** Here $v_p(M)=v$ and $v_p(Y)\ge s-v$, so
($\star$) gives $v_p(X-Y)\ge 3+2s+v$, and the total valuation is at least
$$
(v-s)+(3+2s+v)+(m-1)(s-v)=3+ms+(3-m)v.
$$
Since $m\ge4$, the coefficient of $v$ is negative, and $v\le s-1$, so this is
$$
\ge 3+ms+(3-m)(s-1)=3s+m\ge 3(r-1)+4=3r+1.
$$

**Case $v\ge s$.** Here $v_p(M)\ge s$, $v_p(Y)\ge0$,
$v_p\bigl(\frac{A+2t}{A}\bigr)\ge0$, and the cofactor valuation is $\ge0$, so
by ($\star$) the total valuation is at least
$$
3+s+v+v_p(M)\ge 3+3s\ge 3r.
$$

Thus the terms with $p\mid k$ agree with the corresponding terms of $F(A)$
$\bmod p^{3r}$, and the terms with $p\nmid k$ vanish, proving the theorem. $\square$

## Remarks

- **This does not follow directly from Coster's theorem.** Coster's general form
  states that for
  $u(N,\alpha,\beta,\varepsilon)=\sum_{j=0}^{N}\binom{N}{j}^{\alpha}
  \binom{N+j}{j}^{\beta}\varepsilon^j$ with $\beta\ge3$,
  $u(np^r-1)\equiv u(np^{r-1}-1)\pmod{p^{3r}}$ (see the introduction of [2]).
  Our $F$, with $N\mapsto N-1$, has the shape $\binom{N-1+k}{k}^m$, close to
  $\alpha=0$, $\beta=m$, but the weight $(N+2k)/N$ and the truncation limit
  $KN$ (not $N-1$) differ, so it is not a corollary of Coster's theorem.
  Instead, the proof above uses a Coster-style method (splitting off $p\mid k$
  plus Jacobsthal), but is simpler because the weight matches exactly between levels.
- Step 2 above (the comparison of the $p\mid k$ terms) also holds verbatim for
  $m=3$ (in the case $v<s$ the lower bound is $3+3s\ge3r$). The difficulty for
  $m=3$ lies solely in the cancellation of the sum of the $p\nmid k$ terms in Step 1.
- The proof works for every integer $K\ge1$ and every choice of $\varepsilon=\pm1$.

## References

[1] On $p$-adic approximation of sums of binomial coefficients,
arXiv:1602.02632, https://arxiv.org/pdf/1602.02632
(statement of Jacobsthal's strengthened form).

[2] Supercongruences for Apéry-like Numbers, arXiv:0906.3413,
https://ar5iv.labs.arxiv.org/html/0906.3413
(statement of Coster's general form, near equation (3) in the introduction).
