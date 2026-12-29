# The negative-B slice of Bala's two-parameter supercongruence

Hoechang Ray Kim, 2026-12-30

## Theorem

Let $1\le A<b$ be integers, $p\ge5$ a prime, and $m,r\ge1$. Put
$$S(n)=\sum_{k=0}^{An}\binom{bn}{k}^2,\qquad
T(n)=\sum_{k=0}^{An}(-1)^{n+k}\binom{bn}{k}^2.$$
Then
$$S(mp^r)\equiv S(mp^{r-1}),\qquad T(mp^r)\equiv T(mp^{r-1})\pmod{p^{3r}}.$$

Since $\binom{-bn+k-1}{k}=(-1)^k\binom{bn}{k}$, this is the $B=-b<0$, $A<b$
slice of Bala's conjecture on OEIS A333592/A333593. The $B>0$ case is due to
an alphaXiv preprint (2026-12-09); the argument below is independent of it.

Write $n=mp^r$, $N=bn$, and $\varepsilon=1$ for $S$, $\varepsilon=-1$ for $T$
(the overall sign $(-1)^n$ in $T$ is common to both sides since $p$ is odd).
We split the sum according to whether $p\mid k$.

## Terms with $p\mid k$

Write $k=pj$, $X=bmp^{r-1}$, $Y=j$, so $0\le Y\le Amp^{r-1}<X$ (here $A<b$ is
used) and the term is $\binom{pX}{pY}^2$, to be compared with $\binom XY^2$.
We use the strengthened Jacobsthal congruence in ratio form, for $p>3$ and
$0<Y<X$:
$$v_p\!\left(\frac{\binom{pX}{pY}}{\binom XY}-1\right)\ge 3+v_p(XY(X-Y))
\tag{J}$$
(see Aidagulov–Alekseyev, J. Math. Sci. 233(5), 2018, introduction, eqs. (2)
and (4); the strengthening goes back to Jacobsthal and Kazandzidis).
Put $c=\binom XY$ and $\binom{pX}{pY}=c(1+\delta)$. Then
$v_p(\binom{pX}{pY}^2-c^2)=2v_p(c)+v_p(\delta)$, since $p$ is odd.
From $Yc=X\binom{X-1}{Y-1}$ and $(X-Y)c=X\binom{X-1}{Y}$,
$v_p(c)\ge s_0-v_p(Y)$ and $v_p(c)\ge s_0-v_p(X-Y)$ where
$s_0=v_p(X)\ge r-1$. Hence by (J),
$$v_p\!\left(\binom{pX}{pY}^2-c^2\right)
\ge 3+s_0+2s_0=3+3s_0\ge3r.$$
The signs in $T$ agree on both sides since $p$ is odd. So the $p\mid k$ terms
match those of level $r-1$ term by term modulo $p^{3r}$.

## Terms with $p\nmid k$

It remains to show
$$\sum_{\substack{0\le k\le An\\ p\nmid k}}\varepsilon^k\binom Nk^2\equiv0
\pmod{p^{3r}}.$$
The endpoints $k=0,An$ are divisible by $p$, so the range splits into complete
blocks $k=qp^r+s$ with $0\le q\le Am-1$, $1\le s<p^r$, $p\nmid s$; note
$q<bm$ since $A<b$. We argue block by block. In $T$ the sign is
$\varepsilon^{q+s}$, a block constant times $\varepsilon^s$.

**Exact product expansion.** For $k=qp^r+s$,
$\binom Nk=\frac Nk\binom{N-1}{k-1}$ and
$\binom{N-1}{k-1}=(-1)^{k-1}\prod_{i=1}^{k-1}(1-N/i)$.
The factors with $p^r\mid i$ are $i=up^r$, $1\le u\le q$, with product
$\prod_{u=1}^q(1-bm/u)=(-1)^q\binom{bm-1}{q}$ (nonzero as $q<bm$). Hence,
using that $p^r$ is odd,
$$\binom Nk=p^r\cdot bm\binom{bm-1}{q}\cdot\frac{(-1)^{s-1}}{s}
\cdot\frac{s}{k}\cdot P,\qquad
P:=\prod_{\substack{1\le i<k\\ p^r\nmid i}}\Bigl(1-\frac{bmp^r}{i}\Bigr).
\tag{1}$$
So the block sum is an integer constant times
$$p^{2r}\sum_{\substack{s<p^r\\p\nmid s}}\frac{\varepsilon^s}{s^2}
\Bigl(\frac{s}{k}\Bigr)^2P^2,\tag{2}$$
and it suffices to show the inner sum lies in $p^r\mathbb Z_{(p)}$.

**Log expansion and the $(E,j)$ ledger.** Each factor of $P$ lies in
$1+p\mathbb Z_{(p)}$ and $s/k\in1+p^r\mathbb Z_{(p)}$, so
$(s/k)^2P^2=\exp(2\log(s/k)+2\log P)$ $p$-adically. Now
$$\log P=-\sum_{d\ge1}\frac{(bmp^r)^d}{d}
\sum_{\substack{i<k\\p^r\nmid i}}i^{-d}.$$
Grouping by $j=v_p(i)\in[0,r-1]$, $i=p^ju$ with $p\nmid u$ and
$u\le qp^{r-j}+\lfloor(s-1)/p^j\rfloor$, the $(d,j)$ piece has $p$-exponent
$E=d(r-j)-v_p(d)\ge r-j$ and depends on $s$ only through
$\lfloor(s-1)/p^j\rfloor$, i.e. is constant on intervals
$(tp^j,(t+1)p^j]$. Similarly $\log(s/k)=-\log(1+qp^r/s)$ has pieces of
exponent $\ge r$ (the case $j=0$). Call such pieces atoms $p^Ef(s)$ with
$E+j\ge r$, $E\ge1$, $f$ constant on length-$p^j$ intervals with values in
$\mathbb Z_{(p)}$.

In the exponential, a product of $t$ atoms acquires the factor $1/t!$, so
its exponent is $\sum E_i-v_p(t!)$ and its interval length is governed by
$j=\min j_i$. The atom attaining $j$ contributes $E_i+j\ge r$ and the others
$E_i\ge1$, so the total exponent plus $j$ is at least
$r+(t-1)-v_p(t!)\ge r$, since $v_p(t!)\le(t-1)/(p-1)$. Only finitely many
monomials have bounded exponent, so the series converges in $\mathbb Z_p$
uniformly in $s$ and may be rearranged.

**Block sums.** Two lemmas finish the argument.

*Lemma 1.* $v_p\bigl(\sum_{s<p^r,\,p\nmid s}\varepsilon^s/s^2\bigr)\ge r$.
For $\varepsilon=1$, $s\mapsto2s\bmod p^r$ permutes the units and
$1/(2s\bmod p^r)^2\equiv1/(4s^2)\pmod{p^r}$, so the sum is congruent to a
quarter of itself; $3/4$ is a unit as $p\ge5$ (essential: $p=3$ fails).
For $\varepsilon=-1$, pair $s$ with $p^r-s$; the difference of inverse
squares has valuation $\ge r$.

*Lemma 2.* On an interval $(tp^j,(t+1)p^j]$, the sum of $\varepsilon^s/s^2$
over units $s$ has valuation $\ge j$. For $j=0$ this is trivial. For
$j\ge1$ write $s=tp^j+v$ with $1\le v<p^j$, $p\nmid v$ (note $v=p^j$ is
excluded since $p\nmid s$), expand
$1/(tp^j+v)^2=\sum_{d\ge0}(-1)^d(d+1)(tp^j)^d/v^{d+2}$ $p$-adically, apply
Lemma 1 with $r=j$ to the $d=0$ term, and note the $d\ge1$ terms lie in
$p^j\mathbb Z_{(p)}$; for $\varepsilon=-1$ use that $p^j$ is odd.

Each monomial in the expansion therefore contributes to (2) with valuation
at least $2r+E+j\ge3r$, the constant term contributes by Lemma 1, and
$p^{3r}\mathbb Z_p$ is closed, so the whole $p\nmid k$ part vanishes modulo
$p^{3r}$. This proves the theorem for $S$ and $T$ simultaneously. $\square$

## Remarks

- The hypothesis $b\ge3$ is not needed; $A<b$ and $p\ge5$ are the essential
  conditions. For $A\ge b$ the sum is a full or symmetric sum and follows
  from classical central-binomial towers.
- Novelty: no prior proof of this slice was found; see README. This is a
  "not found" statement, not a priority claim.
- Numerical verification: `verify.py` checks the $p\nmid k$ part and the full
  congruence for several $(A,b,p,r,m)$.
