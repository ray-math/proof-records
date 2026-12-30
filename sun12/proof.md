# A proof of the remaining cases of Sun's Conjecture 1.2(i)

**Hoechang Ray Kim**

## 1. Statement and reduction

Sun conjectured, and Mao proved for $p\equiv1\pmod3$, the following
congruence [Sun, Mao].

**Theorem 1.** Let $p$ be an odd prime and $a\ge1$. If $p\equiv1\pmod3$
or $a>1$, then
\[
\sum_{k=0}^{\lfloor 5p^a/6\rfloor}\frac{\binom{2k}{k}}{16^k}
\equiv\left(\frac{3}{p^a}\right)\pmod{p^2},
\]
where the right-hand side is the Jacobi symbol.

The case $p\equiv1\pmod3$ is Mao's theorem. It remains to treat
$p=3$, $a>1$, and $p>3$, $p\equiv2\pmod3$, $a>1$; in the latter case
$p\equiv5\pmod6$. The excluded case $p\equiv2\pmod3$, $a=1$ is false
in general, e.g. $p=5$ gives $14\not\equiv-1\pmod{25}$.

Sun proved the half-sum, for every odd prime $p$ and $a\ge1$,
\[
\sum_{k=0}^{(p^a-1)/2}\frac{\binom{2k}{k}}{16^k}
\equiv\left(\frac{3}{p^a}\right)\pmod{p^2}
\tag{1.1}
\]
(see [Mao, (1.1)]). Hence, with $N=p^a$, it suffices to prove that the
tail
\[
T_N:=\sum_{k=(N+1)/2}^{\lfloor5N/6\rfloor}\frac{\binom{2k}{k}}{16^k}
\equiv0\pmod{p^2}
\tag{1.2}
\]
in the remaining cases. The proof below reduces both parities of
$a>1$ for $p\equiv5\pmod6$ to two congruences modulo $p$ at the prime
level (Lemma 2.1), and treats $p=3$ by a direct digit argument.

Throughout, $q_p(c)=(c^{p-1}-1)/p$ is the Fermat quotient. For
$p\nmid c$,
\[
c^{(p-1)/2}\equiv\left(\frac{c}{p}\right)
\left(1+\frac{pq_p(c)}2\right)\pmod{p^2},
\tag{1.3}
\]
by squaring both sides and using Euler's criterion to fix the sign.

## 2. The prime-level core

Let $p\equiv5\pmod6$, $p=6\nu-1$, and put
\[
A=\nu-1=\frac{p-5}{6},\qquad d=\frac{p-1}{2}=3\nu-1,\qquad
e=\frac{p+1}{3}=2\nu,\qquad B=d+e=5\nu-1,
\]
\[
\ell=\left(\frac3p\right)=(-1)^\nu,\qquad
\alpha_x=\frac{\binom{2x}{x}}{16^x},\qquad
u_x=\frac{(-4)^x}{\binom{d-1}{x}},\qquad
K=\sum_{x=A}^{d-1}u_x,
\]
\[
\beta_t=\frac{(2t-p)!}{(t!)^2 16^t}\qquad(t>d).
\]

**Lemma 2.1 (core identities).** For $p\equiv5\pmod6$,
\[
K\equiv\frac{u_A}{3}\pmod p,
\qquad
\sum_{x=0}^{A}\alpha_x\equiv\frac{2\ell}{3}\pmod p.
\tag{2.1}
\]

For $p=5$ this is direct: $A=0$, $d=2$, $\ell=-1$, $u_0=1$,
$K=1-4=-3\equiv2\equiv u_0/3\pmod5$, and $\alpha_0=1\equiv2\ell/3
\pmod5$. Assume henceforth in this section that $p>5$, so $\nu\ge2$
and $A\ge1$.

First note that for $d<t\le B$, writing $t=d+s$ with $1\le s\le e$,
\[
\frac{\alpha_t}{p}\equiv-\beta_t\pmod p,
\qquad
\beta_{d+s}\equiv u_{d-s}\pmod p.
\tag{2.2}
\]
Indeed, $v_p\binom{2t}{t}=1$ and the unit part of $(2t)!$ is
$\equiv-(2t-p)!\pmod p$ by Wilson's theorem, giving the first
congruence. For the second, $\beta_{d+1}\equiv(-1)^{d+1}/4\equiv
u_{d-1}\pmod p$ (using $(d!)^2\equiv(-1)^{d+1}$ and $d+1\equiv1/2$),
and both $\beta_{d+s}$ and $u_{d-s}$ satisfy the same recurrence
ratio $s/(2(2s+1))$ modulo $p$ for $1\le s<e$: for $\beta$ this is
\[
\frac{\beta_{d+s+1}}{\beta_{d+s}}
=\frac{(2s+1)(2s)}{16(d+s+1)^2}\equiv\frac{s}{2(2s+1)}\pmod p,
\]
and for $u$ it is $u_{x-1}/u_x=-(d-x)/(4x)$ at $x=d-s$. In
particular $\beta_B\equiv u_A$ and
$\sum_{t=d+1}^{B}\beta_t\equiv K\pmod p$.

### 2.1. $p$-adic Gamma preliminaries

We use the standard properties of Morita's $\Gamma_p$ [Robert,
Chapter 7]: $\Gamma_p:\mathbf Z_p\to\mathbf Z_p^\times$ is locally
analytic, $\Gamma_p(0)=1$,
\[
\frac{\Gamma_p(x+1)}{\Gamma_p(x)}=
\begin{cases}-x,&x\in\mathbf Z_p^\times,\\-1,&x\in p\mathbf Z_p,\end{cases}
\qquad
\Gamma_p(x)\Gamma_p(1-x)=(-1)^{\langle x\rangle},
\]
where $\langle x\rangle$ is the least nonnegative residue of $x$
modulo $p$. Write $L(x)=\Gamma_p'(x)/\Gamma_p(x)$. Mao–Tauraso
[Mao–Tauraso, (8)] record
\[
L(x)\equiv\Gamma_p'(0)+H_{p-\langle-x\rangle-1}\pmod p,
\tag{2.3}
\]
i.e. $L(x)\equiv\Gamma_p'(0)+H_{\langle x\rangle-1}\pmod p$ with
$H_{-1}:=0$ (since $H_{p-1}\equiv0$). Differentiating the reflection
formula gives $L(1-x)\equiv L(x)\pmod p$. Local analyticity gives,
for $\delta\in\mathbf Z_p$,
\[
\Gamma_p(x+p\delta)\equiv\Gamma_p(x)\bigl(1+p\delta L(x)\bigr)
\pmod{p^2}.
\tag{2.4}
\]
The reflection signs we need are
\[
\Gamma_p\!\left(\tfrac16\right)\Gamma_p\!\left(\tfrac56\right)=\ell,
\quad
\Gamma_p\!\left(\tfrac13\right)\Gamma_p\!\left(\tfrac23\right)=1,
\quad
\Gamma_p\!\left(\tfrac12\right)^2=\ell,
\quad
\Gamma_p\!\left(\tfrac14\right)\Gamma_p\!\left(\tfrac34\right)
=\ell\left(\frac2p\right),
\tag{2.5}
\]
since $\langle1/6\rangle=\nu$, $\langle1/3\rangle=2\nu$,
$\langle1/2\rangle=3\nu$, and the last identity is an elementary
check for $p\bmod24\in\{5,11,17,23\}$ (the parity of
$\langle1/4\rangle$ is even, odd, odd, even respectively, matching
$\ell(2/p)=1,-1,-1,1$).

**Lemma 2.2 (duplication, logarithmic form).** For all
$x\in\mathbf Z_p$,
\[
L(x)+L\!\left(x+\tfrac12\right)-2L(2x)\equiv-2q_p(2)\pmod p.
\tag{2.6}
\]

*Proof.* By (2.3) only the residue $a=\langle x\rangle$ matters, and
the constant $\Gamma_p'(0)$ cancels. We use
$H_d\equiv-2q_p(2)\pmod p$ [Mao–Tauraso, Lemma 1] and
$H_{p-1-k}\equiv H_k\pmod p$.

If $0\le a\le d-1$, the residues of $x$, $x+1/2$, $2x$ are $a$,
$a+d+1$, $2a$, and (2.6) becomes
$H_{a-1}+H_{a+d}-2H_{2a-1}\equiv-2q_p(2)$. This follows from
$H_{a+d}\equiv-2q_p(2)+2\sum_{j=1}^a\frac1{2j-1}$ (since
$d+j\equiv(2j-1)/2$) and
$H_{2a-1}=\sum_{j=1}^a\frac1{2j-1}+\frac12H_{a-1}$.

If $a=d$, the residues are $d,0,p-1$ and the combination is
$H_{d-1}-2H_{p-2}\equiv(-2q_p(2)+2)-2=-2q_p(2)$.

If $a=d+r$ with $1\le r\le d$, the residues are $d+r$, $r$, $2r-1$,
and the combination is $H_{d+r-1}+H_{r-1}-2H_{2r-2}$.
Now $H_{d+r-1}\equiv H_{d-r+1}\equiv
-2q_p(2)+2\sum_{i=0}^{r-2}\frac1{2i+1}$ and
$H_{2r-2}=\sum_{i=0}^{r-2}\frac1{2i+1}+\frac12H_{r-1}$, giving
$-2q_p(2)$. ∎

Set
\[
D(x)=\frac{\Gamma_p(x)\Gamma_p(x+1/2)}
{\Gamma_p(1/2)\Gamma_p(2x)}.
\]
By Lemma 2.2, $(\log D)'(x)\equiv-2q_p(2)\pmod p$, so for an integer
$m$ and $\delta\in\mathbf Z_p$,
\[
D(m+p\delta)\equiv D(m)\bigl(1-2p\delta q_p(2)\bigr)\pmod{p^2}.
\tag{2.7}
\]
For $1\le m\le p-1$ one computes directly from the functional
equation that
\[
D(m)=
\begin{cases}2^{1-2m},&m\le d,\\2^{2-2m},&m>d,\end{cases}
\tag{2.8}
\]
the second case acquiring a factor $2/p$ in
$\Gamma_p(m+1/2)/\Gamma_p(1/2)$ from the step at $p/2$, cancelled by
the factor $p$ removed from $\Gamma_p(2m)$.

**Lemma 2.3.** For $p>5$,
\[
D\!\left(\tfrac16\right)\equiv
\left(\frac2p\right)2^\nu\left(1-\frac{pq_p(2)}6\right),\qquad
D\!\left(\tfrac5{12}\right)\equiv
2^{\nu-1}\left(1-\frac{pq_p(2)}6\right)\pmod{p^2}.
\tag{2.9}
\]

*Proof.* For $1/6=\nu-p/6$, (2.7)–(2.8) give
$D(1/6)\equiv2^{1-2\nu}(1+pq_p(2)/3)$, and
$2^{1-2\nu}=2^\nu\cdot2^{-(p-1)/2}\equiv
(2/p)2^\nu(1-pq_p(2)/2)$ by (1.3).

For $5/12$, if $\nu$ is even then $5/12=5\nu/2-5p/12$ with
$5\nu/2\le d$, so $D(5/12)\equiv2^{1-5\nu}(1+5pq_p(2)/6)
\equiv2^{\nu-1}(1-pq_p(2)/6)$, using
$2^{1-5\nu}=2^{\nu-1}2^{-(p-1)}$. If $\nu$ is odd (so $\nu\ge3$ as
$p>5$) then $5/12=(11\nu-1)/2-11p/12$ with
$d<(11\nu-1)/2\le p-1$, so
$D(5/12)\equiv2^{3-11\nu}(1+11pq_p(2)/6)
\equiv2^{\nu-1}(1-pq_p(2)/6)$, using
$2^{3-11\nu}=2^{\nu-1}2^{-2(p-1)}$. ∎

This replaces any appeal to the general multiplication formula: only
the two special values (2.9) are needed, and they are proved above.

### 2.2. Hypergeometric evaluations

We use four terminating evaluations (certificates in the Appendix;
the first two are Ekhad's Theorems 12 and 13 [Ekhad]):
\[
{}_2F_1\!\left[\begin{matrix}-A,&-3A-\frac12\\&\frac12-A\end{matrix};4\right]
=(-27)^A=:F_0,
\tag{2.10}
\]
\[
{}_2F_1\!\left[\begin{matrix}-A,&-3A-\frac32\\&\frac12-A\end{matrix};4\right]
=(-27)^A\frac{(5/6)_A(7/6)_A}{(1/2)_A(3/2)_A}=:F_1,
\tag{2.11}
\]
\[
{}_2F_1\!\left[\begin{matrix}-2\nu,&-3\nu-\frac12\\&
\frac12-2\nu\end{matrix};\tfrac14\right]
=\left(\frac{27}{64}\right)^\nu
\frac{(1/2)_\nu^2}{(1/4)_\nu(3/4)_\nu}=:G_1,
\tag{2.12}
\]
\[
{}_2F_1\!\left[\begin{matrix}-2\nu+1,&-3\nu+\frac32\\&
\frac32-2\nu\end{matrix};\tfrac14\right]
=\frac{16}{27}\left(\frac{27}{64}\right)^\nu
\frac{(5/6)_A(7/6)_A}{(3/4)_A(5/4)_A}=:H_1.
\tag{2.13}
\]
Also, with
$F_2={}_2F_1[-A,-3A-\frac52;\frac12-A;4]$, the contiguous relation
\[
(A+1)F_2=\frac{9(2A+1)}4F_0-\frac{6A+5}4F_1
\tag{2.14}
\]
holds (certificate in the Appendix). Note $6A+5=p$.

Write
$P=\frac{(5/6)_A(7/6)_A}{(1/2)_A(3/2)_A}$ and
$R_H=\frac{(5/6)_A(7/6)_A}{(3/4)_A(5/4)_A}$.

**Lemma 2.4.** $P\equiv4\ell u_A\pmod p$ and $R_H\equiv u_A\pmod p$.

*Proof.* For $P$: each Pochhammer factor is a unit, so
$(x)_A=(-1)^A\Gamma_p(x+A)/\Gamma_p(x)$ for
$x\in\{5/6,7/6,1/2,3/2\}$, and
$x+A$ equals $p/6$, $1/3+p/6$, $-1/3+p/6$, $2/3+p/6$ respectively.
Reducing modulo $p$ and using
$\Gamma_p(7/6)=-\frac16\Gamma_p(1/6)$,
$\Gamma_p(3/2)=-\frac12\Gamma_p(1/2)$,
$\Gamma_p(-1/3)=3\Gamma_p(2/3)$ and (2.5) gives
$P\equiv\Gamma_p(1/3)^3\Gamma_p(1/2)^2/\ell\pmod p$.
Also $u_A=-(-4)^A\Gamma_p(\nu)\Gamma_p(2\nu)/\Gamma_p(d)$ exactly,
whence $u_A\equiv\ell2^{2\nu-3}\Gamma_p(1/6)\Gamma_p(1/3)/
\Gamma_p(1/2)\pmod p$. Therefore, using
$D(1/6)=\Gamma_p(1/6)/(\Gamma_p(1/2)\Gamma_p(1/3)^2)$ and
Lemma 2.3 modulo $p$,
\[
\frac{P}{4\ell u_A}\equiv
\frac{\Gamma_p(1/2)^2}{\ell2^{2\nu-1}D(1/6)}
\equiv\frac{1}{(2/p)2^{3\nu-1}}\equiv1\pmod p.
\]

For $R_H$: separating integers coprime to $6$ and odd integers gives
the exact identity
\[
R_H=2\left(\frac4{27}\right)^A
\frac{(6A+1)!\,A!\,(2A+1)!}{(4A+2)!\,(3A)!\,(2A)!},
\]
while $u_A=(-4)^AA!(2A+1)!/(3A+1)!$. Hence
\[
\frac{R_H}{u_A}
=2(-27)^{-A}(3A+1)\frac{(6A+1)!}{(4A+2)!(2A)!}
=2(-27)^{-A}(3A+1)\frac{\binom{p-3}{2A}}{p-3}.
\]
Modulo $p$: $(-27)^A\equiv-1/9$ (see (2.15) below),
$3A+1\equiv-3/2$, and
$\binom{p-3}{2A}\equiv\binom{-3}{2A}=(2A+2)(2A+1)/2$ with
$2A+2\equiv1/3$, $2A+1\equiv-2/3$. Thus
$R_H/u_A\equiv2\cdot(-9)\cdot(-3/2)\cdot(1/27)=1$. ∎

We also need
\[
(-27)^A\equiv-\frac19\left(1+\frac{pq_p(3)}2\right)\pmod{p^2},
\tag{2.15}
\]
since $27^\nu=3^{(p+1)/2}\equiv3\ell(1+pq_p(3)/2)$ by (1.3) and
$(-1)^A=-\ell$. In particular $F_1\equiv-4\ell u_A/9\pmod p$ by
Lemma 2.4.

### 2.3. The auxiliary sums $S_A(1/16)$ and $S_e(1)$

Mao–Tauraso define
$S_m(x)=\binom{2m}{m}^{-1}\sum_{k=0}^{m-1}\binom{2k}{k}x^{k-m}/(k-m)$
and prove [Mao–Tauraso, Theorem 2] that for $1\le m\le(p-1)/2$,
$\alpha,\beta\in\mathbf Z_p$ with $\beta$ a unit, and $x$ a unit,
\[
S_m(x)\equiv\frac1{\beta p}
\left({}_2F_1\!\left[\begin{matrix}-m,&-\beta p\\&
\frac12-m-\alpha p\end{matrix};\frac1{4x}\right]-1\right)\pmod p.
\tag{2.16}
\]

**Lemma 2.5.**
\[
S_A\!\left(\tfrac1{16}\right)\equiv q_p(3)-3+\frac43\ell u_A,
\qquad
S_e(1)\equiv q_p(3)-\frac23\ell u_A\pmod p.
\tag{2.17}
\]

*Proof.* For $S_A(1/16)$ apply (2.16) with $m=A$, $\alpha=0$,
$\beta=1/2$: since $-p/2=-3A-5/2$,
$S_A(1/16)\equiv2(F_2-1)/p\pmod p$. By (2.14) with $A+1=\nu=(p+1)/6$
and $6A+5=p$,
\[
\nu F_2=\frac{3(p-2)}4F_0-\frac p4F_1.
\]
Insert $F_0$ from (2.15) and $F_1\equiv-4\ell u_A/9\pmod p$ (the
second term only needs $F_1\bmod p$, being multiplied by $p$):
$\nu F_2\equiv\frac16+p\bigl(\frac{q_p(3)-1}{12}+
\frac{\ell u_A}9\bigr)\pmod{p^2}$. Dividing by
$\nu\equiv\frac16(1+p)$ gives
$F_2\equiv1+p\bigl(\frac{q_p(3)}2-\frac32+\frac{2\ell u_A}3\bigr)$,
hence the first formula.

For $S_e(1)$ apply (2.16) with $m=e=2\nu$, $\alpha=0$, $\beta=1/2$:
$S_e(1)\equiv2(G-1)/p$ where
$G={}_2F_1[-2\nu,-3\nu+\frac12;\frac12-2\nu;\frac14]$.
The Gauss contiguous relation
$zF'(z)=\bigl((c-b)F(a,b-1;c;z)+(b-c+az)F(a,b;c;z)\bigr)/(1-z)$
[DLMF, §15.5] at these parameters gives
\[
G=\frac23G_1+\frac{p}{4(4\nu-1)}H_1,
\tag{2.18}
\]
with $G_1,H_1$ as in (2.12)–(2.13). Thus
\[
S_e(1)\equiv\frac{4}{3p}\left(G_1-\frac32\right)
+\frac{H_1}{2(4\nu-1)}\pmod p.
\tag{2.19}
\]
By Lemma 2.4 and $(27/64)^\nu\equiv3\ell/4\pmod p$,
$H_1\equiv4\ell u_A/9\pmod p$; since $4\nu-1\equiv-1/3\pmod p$, the
last term of (2.19) is $-2\ell u_A/3$. It remains to show
\[
G_1\equiv\frac32+\frac{3p}{4}q_p(3)\pmod{p^2}.
\tag{2.20}
\]
Writing the Pochhammers in (2.12) via $\Gamma_p$ (all factors are
units),
\[
G_1=\left(\frac{27}{64}\right)^\nu
\frac{\Gamma_p(2/3+p/6)^2\Gamma_p(1/4)\Gamma_p(3/4)}
{\Gamma_p(1/2)^2\Gamma_p(5/12+p/6)\Gamma_p(11/12+p/6)}.
\]
Now $(27/64)^\nu\equiv\frac{3\ell}4
\bigl(1+p(q_p(3)/2-q_p(2))\bigr)\pmod{p^2}$ by (1.3). Let
$\Gamma_0$ be the $\Gamma_p$-ratio above with the shifts $p/6$
removed. From Lemma 2.3,
$D(1/6)/D(5/12)\equiv2(2/p)\pmod{p^2}$, and expanding the definitions
of $D$ with (2.5) gives $\Gamma_0\equiv2\ell\pmod{p^2}$. By (2.4) the
shifts contribute a factor
$1+\frac p6\bigl(2L(2/3)-L(5/12)-L(11/12)\bigr)$, and the bracket is
$6q_p(2)$: indeed, using $L(1-x)\equiv L(x)$ it equals
$2L(1/3)-L(7/12)-L(1/12)$, and Lemma 2.2 at $x=1/12$ and $x=1/6$
gives $L(1/12)+L(7/12)-2L(1/6)\equiv-2q_p(2)$ and
$L(1/6)-L(1/3)\equiv-2q_p(2)$. Hence the $q_p(2)$ terms cancel and
(2.20) follows. ∎

### 2.4. Proof of Lemma 2.1

Mao–Tauraso [Mao–Tauraso, Theorem 3] prove that for
$1\le m<(p-1)/2$, $x(1-4x)$ prime to $p$, $m'=d-m$, $y=1/(16x)$, and
\[
Q=H_d+H_m-H_{m'}-\bigl(S_d(y)+S_m(x)-S_{m'}(y)\bigr),
\]
one has
\[
\sum_{k=d+1}^{p-1-m'}\binom{2k}{k}y^k
\equiv-\frac{2pyQ}{(1-4y)^{(p+1)/2}}\pmod{p^2}.
\tag{2.21}
\]
Apply this with $m=e$, $x=1$, $y=1/16$, $m'=A$ (note $e<d$ as
$\nu\ge2$). The sum is $\sum_{k=d+1}^{B}\alpha_k$, which by (2.2) is
$\equiv-pK\pmod{p^2}$. On the other hand
$H_d+H_e-H_A\equiv3\pmod p$: indeed $e=\lfloor p/3\rfloor+1$ with
$1/e\equiv3$, $A=\lfloor p/6\rfloor$, and [Mao–Tauraso, Lemma 1]
gives $H_d\equiv-2q_p(2)$, $H_{\lfloor p/3\rfloor}\equiv-3q_p(3)/2$,
$H_A\equiv-2q_p(2)-3q_p(3)/2$. Also $S_d(1/16)\equiv0\pmod p$
[Mao–Tauraso, (10)]. With Lemma 2.5,
\[
Q\equiv3-\bigl(S_e(1)-S_A(1/16)\bigr)\equiv2\ell u_A\pmod p.
\]
Since $(1-4y)^{(p+1)/2}=(3/4)^{3\nu}$ and
$(27/64)^\nu\equiv3\ell/4\pmod p$, the right side of (2.21) is
$-p\ell Q/6\equiv-pu_A/3$. Comparing with $-pK$ gives
$K\equiv u_A/3\pmod p$.

For the $\alpha$-sum, reverse the sum: with
$\mathcal H=\sum_{y=0}^A\frac{(-A)_y}{(1/2-A)_y}4^y$, term ratios
show $\sum_{x=0}^A\alpha_x=\alpha_A\mathcal H$ (both sides have
$y$-th term ratio $4(y-A)/(y-A+1/2)$). But
$\mathcal H\equiv F_1\pmod p$ termwise: the $y$-th term of $F_1$
divided by that of $\mathcal H$ is $(1-p/2)_y/(1)_y\equiv1\pmod p$,
because $-3A-3/2=1-p/2$. Hence
$\sum_{x\le A}\alpha_x\equiv\alpha_AF_1\equiv
\alpha_A(-4\ell u_A/9)\pmod p$. Finally
$\alpha_A\equiv\binom{d}{A}(-1/4)^A\pmod p$ (as
$\binom{-1/2}{A}=(-1)^A\binom{2A}{A}/4^A$), so
$\alpha_Au_A\equiv\binom{d}{A}/\binom{d-1}{A}=d/e\equiv-3/2\pmod p$,
and $\sum_{x\le A}\alpha_x\equiv2\ell/3\pmod p$. ∎

## 3. Digit tools and the reflection reduction

**Lemma 3.1 (unit parts).** Let $u(t!)$ be $t!$ with all factors $p$
removed. Then
$u(t!)\equiv(-1)^{v_p(t!)}\prod_i t_i!\pmod p$, where $t_i$ are the
base-$p$ digits of $t$. Consequently, if $X$ has digits $x_i$,
$k\le X$ has digits $k_i$, and $X-k$ has digits $y_i$, then
\[
u\!\left(\binom{X}{k}\right)\equiv
(-1)^{v_p\binom{X}{k}}\prod_i\frac{x_i!}{k_i!y_i!}\pmod p.
\tag{3.1}
\]

*Proof.* Write $t=qp+r$, $0\le r<p$. Then
$t!=p^qq!\prod_{j\le t,p\nmid j}j$ and
$\prod_{j\le t,p\nmid j}j\equiv((p-1)!)^qr!\equiv(-1)^qr!\pmod p$.
Induction on $t$ gives the formula, the sign exponent being
$\sum_i\lfloor t/p^{i+1}\rfloor=v_p(t!)$. The binomial formula
follows by dividing. ∎

We also use Kummer's theorem: $v_p\binom{X}{k}$ is the number of
borrows when subtracting $k$ from $X$ in base $p$, and
$v_p\binom{2k}{k}$ is the number of carries in $k+k$.

**Lemma 3.2 (reflection).** Let either $N=p^{2b}$ with
$p\equiv5\pmod6$, $b\ge1$, or $N=3^a$ with $a>1$. Put
$n_N=(N-1)/2$, $m_N=\lfloor N/6\rfloor$, and
$U=\sum_{k=m_N}^{n_N-1}(-4)^k/\binom{n_N-1}{k}$. Then
$T_N\equiv-NU\pmod{p^2}$; in particular $v_p(U)\ge2-a$ implies
(1.2).

*Proof.* For $k+\ell=N$, $0<\ell<N/2$, Pan–Sun's reflection
[Mao, (2.3)] gives
$\binom{2k}{k}\equiv-2N/(\ell\binom{2\ell}{\ell})\pmod{p^2}$ in the
$p$-adic sense. In both cases $\ell=N-k$ runs over
$m_N+1,\dots,n_N$ as $k$ runs over the tail. Using
$\binom{2\ell}{\ell}=(-4)^\ell\binom{-1/2}{\ell}$ and
$16^k=16^N/16^\ell$,
\[
T_N\equiv-\frac{2N}{16^N}\sum_{\ell=m_N+1}^{n_N}
\frac{(-4)^\ell}{\ell\binom{-1/2}{\ell}}\pmod{p^2}.
\]
Now $\binom{n_N}{\ell}/\binom{-1/2}{\ell}
=\prod_{j<\ell}(1-N/(2j+1))\equiv1\pmod p$, since
$v_p(N/(2j+1))\ge1$ for $2j+1<N$; and
$v_p(\ell\binom{n_N}{\ell})\le a-1$, because $n_N$ has all digits
$(p-1)/2$, so if $v_p(\ell)=s$ there are no borrows below position
$s$ and none out of the top position. Hence replacing
$\binom{-1/2}{\ell}$ by $\binom{n_N}{\ell}$ changes each term by
valuation $\ge2$ after the prefactor. Since
$\ell\binom{n_N}{\ell}=n_N\binom{n_N-1}{\ell-1}$, the sum becomes
$-4U/n_N$, so $T_N\equiv 8NU/(16^Nn_N)$. Finally
$8/(16^Nn_N)\equiv-1\pmod p$ (as $16^N\equiv16$ and
$n_N\equiv-1/2\pmod p$) and $v_p(U)\ge-(a-1)$, so
$T_N\equiv-NU\pmod{p^2}$. ∎

## 4. Even exponent $a=2b$, $p\equiv5\pmod6$

Keep the notation of §2 and let $q=p^{2b}$, $X=(q-1)/2-1$. The
base-$p$ digits of $X$ are $d-1$ followed by $d$'s, and those of
$m_q=(q-1)/6$ alternate $B,A,B,A,\dots$ from the bottom. By
Lemma 3.2 it suffices to show $v_p(U)\ge2-2b$, i.e. that the terms
of minimal valuation $-(2b-1)$ cancel modulo $p$.

By Kummer, $v_p\binom{X}{k}=2b-1$ iff there is a borrow in every
position $0,\dots,2b-2$ and none out of the top; this is equivalent
to $k_i\ge d$ for $i\le2b-2$ and top digit $x:=k_{2b-1}\le d-1$.
The condition $k\ge m_q$ is then equivalent to $x>A$, or $x=A$ and
$k_{2b-2}\ge B$ (at the next position $m_q$ has digit $A<d\le k_i$,
so the comparison cannot stay tight below position $2b-2$).

For such $k$, Lemma 3.1 and $(-4)^{k_ip^i}\equiv(-4)^{k_i}\pmod p$
give, with $g(s)=(-4)^ss!(3d-s)!/d!$,
\[
p^{2b-1}\frac{(-4)^k}{\binom{X}{k}}
\equiv-u_x\prod_{i=0}^{2b-2}g(k_i)\pmod p,
\]
since the top digit contributes $u_x/d$, the bottom digit
$d\,g(k_0)$, and each middle digit $g(k_i)$. Now
$g(d+r)\equiv-(-4)^{d+r}(-1)^r\binom{d+r}{r}\pmod p$ for
$0\le r\le d$ (using $r!(p-1-r)!\equiv(-1)^{r+1}$), and
\[
\sum_{s=d}^{2d}g(s)\equiv-\sum_{r=0}^d(-4)^{d+r}(-1)^r\binom{d+r}{r}
\equiv-12^d\equiv-\ell\pmod p,
\]
because $(-1)^r\binom{d+r}{r}\equiv\binom{d}{r}\pmod p$. Also
$\sum_{s=B}^{2d}g(s)\equiv-\sum_{t=0}^A\alpha_t\pmod p$: putting
$r=d-t$ in the summand gives $\binom{d}{t}(-1/4)^t\equiv\alpha_t$.
Therefore the minimal-valuation contribution is
\[
\ell(K-u_A)+u_A\sum_{t=0}^A\alpha_t
=\ell K-u_A\Bigl(\ell-\sum_{t=0}^A\alpha_t\Bigr)\pmod p,
\]
which vanishes by Lemma 2.1. Hence $v_p(U)\ge2-2b$ and
$T_q\equiv0\pmod{p^2}$.

## 5. Odd exponent $a=2b+1\ge3$, $p\equiv5\pmod6$

Let $N=p^{2b+1}$; the tail is $k=(N+1)/2,\dots,(5N-1)/6$. Write
$t_k=\binom{2k}{k}/16^k$. If all base-$p$ digits of $k$ were $\le d$
then $k\le(N-1)/2$, so in the tail some digit is $\ge d+1$ and
$v_p(t_k)\ge1$. We classify $v_p(t_k)=1$: the top digit
$t=x_{2b}$ cannot be $\le d-1$ (then $k<(N-1)/2$) nor equal $d$
(a unique carry below the top would force a digit $<d$ above it,
again giving $k<(N-1)/2$; a carry out of the top with $t=d$ would
require a second carry below). Hence $t\ge d+1$, the unique carry
is at the top, and all lower digits satisfy $x_i\le d$. The upper
bound $(5N-1)/6=Bp^{2b}+(p^{2b}-1)/6$ forces $t\le B$, and if
$t=B$ then $x_{2b-1}\le A$ (the next digit of the bound is $B>d\ge
x_{2b-2}$, so no further restriction arises). These conditions are
also sufficient for $v_p(t_k)=1$.

For such $k$, Lemma 3.1 applied to $\binom{2k}{k}$ (digits of $2k$
are $2x_i$ below the top and $2t-p$ at the top) gives
\[
\frac{t_k}{p}\equiv-\Bigl(\prod_{i<2b}\alpha_{x_i}\Bigr)\beta_t
\pmod p.
\]
Summing and using $\sum_{x=0}^d\alpha_x\equiv\ell\pmod p$ (the case
$a=1$ of (1.1)),
\[
\sum_{v_p(t_k)=1}\frac{t_k}{p}
\equiv-\left[\sum_{t=d+1}^{B-1}\beta_t
+\beta_B\,\ell\sum_{x=0}^A\alpha_x\right]\pmod p.
\]
By (2.2) the bracket is
$(K-u_A)+u_A\ell\cdot(2\ell/3)=K-u_A/3\equiv0$ by Lemma 2.1. Terms
with $v_p(t_k)\ge2$ vanish modulo $p^2$, so $T_N\equiv0\pmod{p^2}$.
Note $a\ge3$ is essential: for $a=1$ there are no lower digits and
the tail is $-pu_A/3\not\equiv0$ in general.

## 6. The case $p=3$, $a>1$

Let $N=3^a$. By Lemma 3.2 it suffices to show $v_3(U)\ge2-a$.
Here $X=n_N-1$ has base-$3$ digits $[0,1,1,\dots,1]$ and
$m_N=(3^{a-1}-1)/2$ has lower $a-1$ digits $1$ and top digit $0$.
By Kummer, $v_3\binom{X}{k}=a-1$ iff $k$ has top digit $0$ and each
lower digit in $\{1,2\}$; such $k$ automatically satisfy
$m_N\le k\le X$. For these $k$, Lemma 3.1 gives
$3^{a-1}(-4)^k/\binom{X}{k}\equiv(-1)^{k_0+\cdots+k_{a-2}}\pmod3$,
whose sum over $k_i\in\{1,2\}$ is
$\prod_{i=0}^{a-2}((-1)+1)=0$. Hence $v_3(U)\ge2-a$,
$T_N\equiv0\pmod9$, and (1.1) gives the theorem since
$(3/3^a)=0$.

Combining Mao's case $p\equiv1\pmod3$ with §§4–6 proves Theorem 1. ∎

## Appendix: Zeilberger certificates

Each identity (2.10)–(2.13) is proved by Zeilberger's method. Write
$f_m(k)$ for the $k$-th summand divided by the claimed closed form
($m=A$ for (2.10)–(2.11), $m=\nu$ for (2.12)–(2.13)). For the
rational function $R(m,k)$ in the table below, $G(m,k)=R(m,k)f_m(k)$
satisfies
\[
f_{m+1}(k)-f_m(k)=G(m,k+1)-G(m,k),
\tag{A.1}
\]
which after division by $f_m(k)$ is an identity of rational
functions in $m,k$, verified by direct algebra. The apparent poles
of $R$ cancel against factorial factors of $f_m$: $G$ contains the
factor $1/(A+1-k)!$ for (2.10)–(2.11), $1/(2\nu+2-k)!$ for (2.12),
and $1/(2\nu+1-k)!$ for (2.13), while the remaining denominator
factors are odd linear forms in $k$, hence nonzero at integer $k$.
Also $G(m,0)=0$ from the factor $k$. Summing (A.1) over
$k=0,\dots,A+1$ (resp. $0,\dots,2\nu+2$; $0,\dots,2\nu+1$) therefore
telescopes to $0$, so the normalized sums are constant in $m$. The
initial values are $1$ at $A=0$ for (2.10)–(2.11), $1$ at $\nu=0$
for (2.12), and $1/4$ at $\nu=1$ for (2.13), matching both sides.

For (2.10):
\[
R=\frac{\frac19k(2A+1-2k)
(84A^2+172A-60Ak+12k^2-64k+87)}
{(6A+7-2k)(6A+5-2k)(6A+3-2k)(A+1-k)}.
\]
For (2.11):
\[
R=\frac{\frac13k(2A+1-2k)
(28A^2+76A-20Ak+51-28k+4k^2)}
{(6A+9-2k)(6A+7-2k)(6A+5-2k)(A+1-k)}.
\]
For (2.12):
\[
R=\frac{k(4\nu+1-2k)P_G}
{(2\nu+1-k)(2\nu+2-k)(6\nu+3-2k)(6\nu+5-2k)(6\nu+7-2k)},
\]
\[
P_G=\tfrac49\bigl(12k^3-144k^2\nu-128k^2+684k\nu^2+1232k\nu
+545k-888\nu^3-2312\nu^2-1954\nu-534\bigr).
\]
For (2.13):
\[
R=\frac{k(4\nu-1-2k)P_H}
{(2\nu-k)(2\nu+1-k)(6\nu-1-2k)(6\nu+1-2k)(6\nu+3-2k)},
\]
\[
P_H=\tfrac43\bigl(4k^3-48k^2\nu-12k^2+228k\nu^2+120k\nu+11k
-296\nu^3-228\nu^2-46\nu-3\bigr).
\]

For the contiguous relation (2.14), let $T_k$ be the $k$-th term of
$F_2$ and
\[
\mathcal B(k)=(A+1)-\frac{9(2A+1)}4
\frac{(-3A-\frac12)_k}{(-3A-\frac52)_k}
+\frac{6A+5}4\frac{(-3A-\frac32)_k}{(-3A-\frac52)_k},
\]
so that $\sum_kT_k\mathcal B(k)$ is the difference of the two sides
of (2.14). With $R(k)=k(2A+1-2k)/(2(6A+5))$ and $G(k)=R(k)T_k$,
\[
G(k+1)-G(k)=\mathcal B(k)T_k,
\]
again a rational identity after division by $T_k$. Since $G(0)=0$
and $G(A+1)=0$ (as $T_{A+1}=0$ and $R(A+1)$ is finite), summing over
$k=0,\dots,A$ gives (2.14).

## References

- [Sun] Z.-W. Sun, *Fibonacci numbers modulo cubes of primes*,
  Taiwanese J. Math. 17 (2013), 1523–1543. Conjecture 1.2(i) and
  the half-sum (1.1).
- [Mao] G.-S. Mao, *On a supercongruence conjecture of Z.-W. Sun*,
  Chin. Ann. Math. Ser. B 43 (2022), 417–424; arXiv:2003.14221.
  Theorem 1.1 ($p\equiv1\pmod3$) and the reflection (2.3).
- [Pan–Sun] H. Pan, Z.-W. Sun, *Proof of three conjectures of
  congruences*, Sci. China Math. 57 (2014), 2091–2102. Source of
  the reflection congruence.
- [Mao–Tauraso] G.-S. Mao, R. Tauraso, *Three pairs of congruences
  concerning sums of central binomial coefficients*,
  arXiv:2004.09155. Lemma 1, (8), (10), Theorems 2 and 3.
- [Ekhad] S. B. Ekhad, *Forty "strange" hypergeometric series
  evaluations*, Personal Journal of Ekhad and Zeilberger.
  Theorems 12 and 13 are (2.10) and (2.11).
- [Robert] A. M. Robert, *A Course in $p$-adic Analysis*, Graduate
  Texts in Mathematics 198, Springer, 2000. Chapter 7 for
  $\Gamma_p$.
- [DLMF] NIST Digital Library of Mathematical Functions, §15.5,
  Gauss contiguous relations.
