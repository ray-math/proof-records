# The ballot-number odd-power tower, uniformly in odd r ≥ 3

Hoechang Ray Kim, 2026-12-30.

This note uniformizes the block-decomposition proof of the $r=5$ case
(Medrov, PR #50874 in `lefttosolve2/open-math-agents`,
`proofs/oeis-a361889.lean`) to every odd $r\ge3$. The cases $r=3,5,7$
were already solved (PRs #10575/#68663, #50874, #51115 respectively);
the new slice claimed here is odd $r\ge9$. This is a paper proof; no
Lean formalization was carried out. Novelty is at the level of "no
proof found" for general odd $r$ (in particular $r\ge9$) in the
sources checked on 2026-12-30; an unindexed prior proof may exist.

## Statement and notation

For odd $r\ge3$ and $N\ge1$, let

$$S_r(N)=\sum_{k=0}^{N-1}\Bigl(\binom{2N-1}{k}-\binom{2N-1}{k-1}\Bigr)^r,
\qquad c_r(N)=\frac{S_r(N)}{\binom{2N-1}{N-1}}$$

(with $\binom{\cdot}{-1}=0$). Then (i) $c_r(N)$ is an integer, and
(ii) for every **prime** $p\ge5$ and all $n,t\ge1$,
$c_r(np^t)\equiv c_r(np^{t-1})\pmod{p^{3t}}$.

Write $u_k=\binom{2N-1}{k}$, $v_k=\binom{2N-1}{k-1}$ ($v_0=0$),
$s_k=u_k+v_k=\binom{2N}{k}$, $\delta_k=u_k-v_k$,
$\mathrm{center}(N)=\binom{2N-1}{N-1}$, and
$\mathrm{full}(N)=\binom{2N}{N}=2\,\mathrm{center}(N)$.
For the tower step put $M=np^{t-1}\ge1$ and $N=pM$; it suffices to
show $c_r(pM)\equiv c_r(M)\pmod{p^{3t}}$.

## Reused $r$-independent material

The following are taken from Medrov's $r=5$ file (PR #50874,
`proofs/oeis-a361889.lean`); none of them involves the exponent $r$,
which is what makes the uniformization possible. Line numbers refer
to the PR head `827148a`.

**(A) Weighted reflection divisibility**
(`BallotFiveWeighted.choose_dvd_weighted`, line 3558).
For $0\le m\le n$ and $h,a,b\ge0$, with $L_k=\binom nk$ and
$R_k=\binom n{k-1}$ ($R_0=0$),

$$\binom nm\ \Big|\ \sum_{k=0}^{m}(n+1-2k)^{2h}
\bigl(L_k^aR_k^b-L_k^bR_k^a\bigr).$$

Sketch ($q$-Lucas plus reflection, as in the Lean `weighted_zero`):
the analogous $q$-polynomial with weight
$([n+1-k]_q-[k]_q)^{2h}$ is divisible by $\binom nm_q$.
Since $\binom nm_q=\prod\Phi_d$ over $d\ge2$ with
$n\bmod d<m\bmod d$, fix such a $d$ and a primitive $d$-th root of
unity $\zeta$. By $q$-Lucas,
$\binom nk_q(\zeta)=\binom{\lfloor n/d\rfloor}{\lfloor k/d\rfloor}
\binom{s}{k\bmod d}_q(\zeta)$ with $s=n\bmod d$, and the weight
reduces to $([s+1-\rho]_q-[\rho]_q)^{2h}$, $\rho=k\bmod d$.
Terms with $\rho>s+1$ vanish; because $s<m\bmod d$, every pair
$(\lfloor k/d\rfloor,\rho)$ with $\rho\le s+1$ that occurs in the
range $0\le k\le m$ occurs completely within its block, so no block
is truncated. At $\rho=0$ the $R$-factor is handled by
$bp(0)=0$, $bp(\rho)=\binom{s}{\rho-1}_q$ for $\rho\ge1$, matching
$R_0=0$. Within each block $\lfloor k/d\rfloor$, the reflection
$\rho\leftrightarrow s+1-\rho$ swaps $L$ and $R$ and kills the
antisymmetric sum. The divisor is monic, so divisibility holds in
$\mathbb Z[q]$; setting $q=1$ gives (A). The exponents $a,b$ are
unrestricted.

**(B) Polynomial approximation of the unit factorial**
(`BallotGamma.approximation`, line 567).
For a **prime** $p\ge5$ and $H\ge1$ there is $Q_0\in\mathbb Z[X]$
such that for every $a\ge0$, in $\mathbb Z/p^H$,

$$1+p^3Q_0(a)=U(a):=\prod_{i<a}\prod_{1\le j<p}(1+pi/j),
\qquad (1+p^3Q_0(-a))\,U(a)=1,$$

where $1/j$ denotes the inverse in $\mathbb Z/p^H$.
(The block expansion $\prod_{j<p}(1+px/j)
=1+\sum_{d\ge1}p^{\max(3,d)}t_dx^d$ is an identity in
$\mathbb Z/p^H$, with the $t_d$ integral after absorbing
representatives of the denominator inverses, as in the Lean
`block_expansion`; the $X$-coefficient is divisible by $p^2$ and
the $X^2$-coefficient by $p$, which uses $p\ge5$ prime
(`G_linear`/`G_quadratic`). Newton interpolation of the nested
power sums and the reflection $x\mapsto-1-x$ give the rest.
$r$ does not appear.)

**(C) Central binomial scaling** (the "kazan" lemma,
`B02R2EpochKazan.kazan`, line 1520).
For a **prime** $p\ge5$ and $B\le A$,

$$p^{\,v_p\binom AB+3+3\min(v_pB,\,v_p(A-B))}\ \Big|\
\binom{pA}{pB}-\binom AB.$$

With $A=2M$, $B=M$ and $v_pM\ge t-1$ this gives
$p^{3t+v_p(\mathrm{full}(M))}\mid\mathrm{full}(pM)-\mathrm{full}(M)$.

**(D) Scaling and polynomial machinery.** Beyond (A)–(C), the proof
below also reuses the following $r$-independent pieces of the same
$r=5$ file: the scaling lemma `BallotScale.upper_lower_scale`
(line 2401, for $k<2M$), `BallotGamma.integer_defect` (line 646),
`parity_parts` (line 668), `halfInverse` (line 708), and the
reflection, adjacency, and path constructions of the shell section.
Only the sections defining $E$, the shell congruences, and the
moments mention the exponent, and those are rewritten below for
general odd $r$.

## 1. Integrality (Gould divisibility, every odd r)

Expanding $(L_k-R_k)^r$ and pairing $a\leftrightarrow r-a$ (possible
since $r$ is odd), the terms with $a+b=r$, $a>r/2$, group as
$\binom ra(-1)^{r-a}\bigl(L_k^aR_k^{r-a}-L_k^{r-a}R_k^a\bigr)$.
Applying (A) with $n=2N-1$, $m=N-1$, $h=0$ shows each pair's
$k$-sum is divisible by $\mathrm{center}(N)$; the end pair $(r,0)$
is included in (A), so no telescoping is needed. Hence
$\mathrm{center}(N)\mid S_r(N)$, i.e. $c_r(N)\in\mathbb Z$.
The only $r$-dependence is the number of pairs.

## 2. Correction-term decomposition

$$E_r(N,k)=\sum_{\substack{1\le i<r\\ i\ \mathrm{odd}}}
\binom ri s_k^{\,r-i}\delta_k^{\,i},\qquad
\mathrm{Corr}_r(N)=\sum_{k=0}^{N-1}E_r(N,k).$$

From the binomial expansions of $s_k\pm\delta_k=2u_k,2v_k$,
$\delta_k^r=2^{r-1}(u_k^r-v_k^r)-E_r(N,k)$, and
$\sum_{k<N}(u_k^r-v_k^r)=\mathrm{center}(N)^r$ telescopes, so

$$S_r(N)=2^{r-1}\mathrm{center}(N)^r-\mathrm{Corr}_r(N).$$

For $r=5$ this is $E_5=s_k^2(10\delta_k^3+5s_k^2\delta_k)$, as in
the $r=5$ file.

## 3. Reduction to the correction difference

Since $2S_r(N)=\mathrm{full}(N)c_r(N)$, the identity
$2(S_r(pM)-S_r(M))=(\mathrm{full}(pM)-\mathrm{full}(M))c_r(pM)
+\mathrm{full}(M)(c_r(pM)-c_r(M))$ holds. Writing
$\mathrm{full}(M)=p^{v}\cdot w$ with $p\nmid w$ and peeling off the
factor $p^v$ (the `peel`/`gain_step_iff` step of the $r=5$ file),
and using (C) for $\mathrm{full}(pM)-\mathrm{full}(M)$, the target
congruence is equivalent to the numerator gain

$$p^{3t+v_p(\mathrm{full}(M))}\mid 2\bigl(S_r(pM)-S_r(M)\bigr).$$

In the decomposition of §2, the central term already has this
divisibility: (C) gives $p^H\mid\mathrm{center}(pM)-\mathrm{center}(M)$
for $H:=3t+v_p(\mathrm{full}(M))$ ($p$ odd, so center and full
differ by a unit), and $a^r-b^r$ is a multiple of $a-b$. It
therefore suffices to show

$$p^H\mid \mathrm{Corr}_r(pM)-\mathrm{Corr}_r(M).$$

Note also the modulus supply $p^H\mid p^3M^3\mathrm{center}(M)$,
since $3+3v_pM+v_p(\mathrm{center}(M))\ge 3t+v_p(\mathrm{full}(M))=H$
using $M=np^{t-1}$.

## 4. Block shell congruences

Let $p\ge5$ be **prime**, $H\ge1$, $M\ge1$. There exist
$P,Q\in\mathbb Z[X]$ (allowed to depend on $p,H,M,r$; $Q$ also on
the chosen representative of $2^{-1}\bmod p^H$, see below) such that
for every $k<M$, modulo $p^H$,

$$\begin{aligned}
E_r(pM,pk)-E_r(M,k)
&\equiv p^3\,Mk(2M-k)\,P((M-k)^2)\,E_r(M,k), \tag{E1}\\
\sum_{i=1}^{p-1}E_r(pM,pk+i)
&\equiv p^3M^2u_k^{\,r}\,x\,Q(x^2),\quad x=2M-1-2k. \tag{E2}
\end{aligned}$$

### (E1): multiple indices

With $f(a)=1+p^3Q_0(a)$ from (B), set
$J(k)=f(2M)f(-k)f(k-2M)$. For $0\le k\le 2M$ the inverse clause of
(B) applies and $J(k)=U(2M)/(U(k)U(2M-k))$ in $\mathbb Z/p^H$;
this range covers both $k$ and the reflected index $2M-k$ used in
the averaging below. The scaling identities
$u_{pk}^{(pM)}=J(k)u_k$ and $v_{pk}^{(pM)}=J(k)v_k$ are the reused
lemma `upper_lower_scale` (D): the factor $p$ is cancelled first
inside an identity of integers (the F3/gg decomposition there),
and only the unit part $\mathrm{base}^{2M}$ is then discarded
modulo $p^H$ — no cancellation of $pM$ modulo $p^H$ is performed.
Moreover $J(2M-k)=J(k)$ and $J(k)^{-1}=f(-2M)f(k)f(2M-k)$, and the
polynomial defect identity (`integer_defect`, roots at $b=0$,
$b=a$, $a=0$) gives

$$J(k)-J(k)^{-1}=p^3(2M)k(2M-k)W(k),\qquad W\in\mathbb Z[X].$$

Since $J\equiv1\pmod{p^3}$, $J+1$ is a unit modulo $p^H$ and its
inverse is a polynomial in $k$ via the geometric series in $J-1$
(`halfInverse`; $(J-1)^H\equiv0\pmod{p^H}$). Hence

$$J(k)^r-1=(J-J^{-1})\cdot\frac{J}{J+1}\sum_{i=0}^{r-1}J^i
=p^3(2M)k(2M-k)W_r(k),$$

where $r$ enters only through the length-$r$ geometric sum — no
condition such as $r<p$ is needed. Averaging the expressions at
$k$ and $2M-k$, the sum $W_r(k)+W_r(2M-k)$ is a polynomial in
$(M-k)^2$ (`parity_parts`), giving $P$. Since $E_r$ is homogeneous
of degree $r$ in $(u,v)$, $E_r(pM,pk)=J(k)^rE_r(M,k)$, and
subtracting $E_r(M,k)$ yields (E1).

### (E2): interior indices

For $1\le i<p$ write $a=u_{pk+i}^{(pM)}$, $b=u_{pk+i-1}^{(pM)}$.
The adjacency identity $(pk+i)(a+b)=2pMb$ gives $s=a+b=\tau b$ and
$\delta=a-b=(\tau-2)b$ with $\tau=2pM/(pk+i)$. Both $\tau$ and
$b/u_{pk}^{(pM)}$ are given by integer polynomials in $k$: inverses
are taken as $(pk+i)^{\varphi(p^H)-1}$ (valid since $p$ is prime
and $p\nmid pk+i$), and the path factor is
$\prod_{j<i}\bigl(\frac{2pM}{pk+j}-1\bigr)$. The key point is

$$E_r=b^r\Phi_r(\tau),\qquad
\Phi_r(\tau)=\sum_{\substack{1\le i<r\\ i\ \mathrm{odd}}}
\binom ri\tau^{r-i}(\tau-2)^i
=2^{r-1}\bigl[(\tau-1)^r-1\bigr]-(\tau-2)^r,$$

and for odd $r$, $\Phi_r(0)=\Phi_r'(0)=0$, so
$\Phi_r(\tau)=\tau^2\Psi_r(\tau)$ with $\Psi_r\in\mathbb Z[\tau]$
and $\Psi_r(0)=-r(r-1)2^{r-3}$ ($r\ge3$). With
$\tau^2=4p^2M^2z^2$, where $z$ is the polynomial representative of
$(pk+i)^{-1}$, and $\mathrm{path}=b/u_{pk}^{(pM)}$,

$$E_r(pM,pk+i)=p^2M^2\bigl(u_{pk}^{(pM)}\bigr)^r\mathrm{piece}_i(k),
\qquad
\mathrm{piece}_i=4z^2\Psi_r(2pMz)\,\mathrm{path}^r\in\mathbb Z[X].$$

Modulo $p$ we have $z\equiv i^{-1}$, $\mathrm{path}\equiv(-1)^{i-1}$
(using $r$ odd for the power), and $\tau\equiv0$, so
$\mathrm{piece}_i\equiv -r(r-1)2^{r-1}(-1)^{i-1}i^{-2}$, a constant.
The pairs $i\leftrightarrow p-i$ cancel (if $p\mid r(r-1)$ the
coefficient is already $0$, which is even better), so
$\sum_i\mathrm{piece}_i$ is divisible by $p$ as a polynomial.
Absorbing $u_{pk}^{(pM)}=J(k)u_k$ gives the block sum
$=p^3M^2u_k^rV(k)$ modulo $p^H$, with $V\in\mathbb Z[X]$, valid for
all $k<2M$.

Finally reflect: $E_r(N,2N-t)=-E_r(N,t)$ (swapping $u,v$; $E_r$ is
odd in $\delta$). For $k'=2M-1-k$, reindexing the block by
$i\leftrightarrow p-i$ shows the block sum at $k'$ is the negative
of that at $k$, and $u_{k'}=u_k$; hence
$2\cdot(\text{block sum})=p^3M^2u_k^r(V(k)-V(k'))$. Separating even
and odd parts, $V(k)-V(k')=2xQ(x^2)$ holds modulo $p^H$, where the
factor $2$ is divided out using a chosen representative $A$ of
$2^{-1}\bmod p^H$; thus $Q\in\mathbb Z[X]$ depends on that choice,
which is harmless. Cancelling the $2$ gives (E2).

This is exactly where naive power-sum interpolation would break
for $r\ge p$; only the factor $\tau^2$ in $\Phi_r$ and the
$i\leftrightarrow p-i$ cancellation are used, so the size of $r$
is irrelevant.

## 5. Moment assembly

$$\mathrm{even}_r(M,d)=\sum_{k<M}(M-k)^d\binom{2M}{k}^r,\qquad
\mathrm{odd}_r(M,d)=\sum_{k<M}(2M-1-2k)^d u_k^r.$$

For odd $s\le r$, $(L-R)^s(L+R)^{r-s}$ is an antisymmetric
homogeneous polynomial of degree $r$ in $(L,R)$, hence an integer
combination of antisymmetric monomials, and (A) applies.

- **Even row.** With $n=2M-1$, $m=M-1$ the displacement is
  $2(M-k)$, $L+R=\binom{2M}{k}$, and
  $(M-k)\binom{2M}{k}=M\delta_k$, so
  $\mathrm{center}(M)M^s\mid2^{2h}\mathrm{even}_r(M,2h+s)$.
  For odd $d$, taking $s=\min(d,r)$ (odd) and $h=(d-s)/2$,
  $$\mathrm{center}(M)M^{\min(d,r)}\mid2^{\,d-\min(d,r)}
  \mathrm{even}_r(M,d). \tag{Even}$$
  (The $r=5$ case has $\min(d,5)$; here it is $\min(d,r)$.)
- **Odd row.** With $n=2M-2$, $m=M-1$, $s=1$: here
  $L+R=u_k$ and the drift identity $(2M-1)(L-R)=xu_k$ holds with
  $x=2M-1-2k$, while $(2M-1)\binom{2M-2}{M-1}=M\,\mathrm{center}(M)$.
  Hence
  $$M\,\mathrm{center}(M)\mid\mathrm{odd}_r(M,d)
  \qquad(d\ \mathrm{odd}). \tag{Odd}$$

**Multiple blocks.** Put $t=M-k$, $B=\binom{2M}{k}$, and
$K_k=Mk(2M-k)E_r(M,k)=M(M^2-t^2)E_r(M,k)$ ($M\ge1$ throughout).
From $M\delta_k=tB$,
$M^{r-2}E_r(M,k)=B^r\sum_{i\ \mathrm{odd}<r}\binom riM^{r-2-i}t^i$,
so

$$M^{r-3}K_k=B^r\sum_{\substack{1\le d\le r\\ d\ \mathrm{odd}}}
c_{r,d}M^{r-d}t^d,\qquad c_{r,d}\in\mathbb Z,$$

with $c_{r,d}=\binom rd-\binom r{d-2}$ for $d<r$ (convention
$\binom r{-1}=0$ at $d=1$) and $c_{r,r}=-\binom r{r-2}$; e.g. for
$r=9$: $9M^8t+75M^6t^3+42M^4t^5-90M^2t^7-36t^9$.
For each $h\ge0$ and odd $d\le r$, $s=\min(2h+d,r)\ge d$, so
multiplying (Even) (at exponent $2h+d$) by $c_{r,d}M^{r-d}2^{s-d}$
gives
$\mathrm{center}(M)M^r\mid c_{r,d}M^{r-d}2^{2h}
\mathrm{even}_r(M,2h+d)$. Summing over $d$ yields
$M^{r-3}\bigl(2^{2h}\sum_kK_kt^{2h}\bigr)
=M^{r-3}\mathrm{center}(M)M^3\cdot(\text{integer})$, and cancelling
$M^{r-3}\ne0$ (this uses $r\ge3$) gives
$\mathrm{center}(M)M^3\mid2^{2h}\sum_kK_k((M-k)^2)^h$.
Expanding $P$ and using that $2$ is a unit modulo $p^H$, the
modulus supply gives $p^H\mid\sum_k p^3K_kP((M-k)^2)$: the sum of
the right-hand sides of (E1) is divisible by $p^H$.

**Interior blocks.** Expanding $Q$, the right-hand side of (E2) is
a sum of terms $p^3M^2\mathrm{odd}_r(M,2h+1)$, each a multiple of
$M^3\mathrm{center}(M)$ by (Odd), hence divisible by $p^H$ by the
modulus supply.

Combining the block decomposition
$\mathrm{Corr}_r(pM)=\sum_{k<M}\sum_{i=0}^{p-1}E_r(pM,pk+i)$ with
(E1) and (E2) gives $p^H\mid\mathrm{Corr}_r(pM)-\mathrm{Corr}_r(M)$,
and §3 then gives $c_r(pM)\equiv c_r(M)\pmod{p^{3t}}$. ∎

## Where r enters

| Step | $r$-dependence | Restriction |
|---|---|---|
| Integrality | antisymmetric pairs $a=1,\dots,r-1$ | none ((A) allows all $a,b$) |
| Decomposition $E_r$ | odd $i<r$ | $r$ odd |
| $J^r-1$ | geometric sum $\sum_{i<r}J^i$ | none (no $r<p$ needed) |
| Interior blocks | $\Phi_r=\tau^2\Psi_r$, $\Psi_r(0)=-r(r-1)2^{r-3}$ | odd $r\ge3$; $p\mid r(r-1)$ helps |
| Moments | $s=\min(d,r)$, cancelling $M^{r-3}$ | $r\ge3$ |
| Inputs (A)–(D) | none | $p\ge5$ prime used in (B), (C), (D) |

## Verification and scope

- Paper proof only; no Lean formalization. To formalize, keep the
  (A)–(D) material of the $r=5$ file and generalize the exponent
  $5$ to a variable odd $r$ in the $E$, shell, and moments
  sections, following the table above.
- The proof was checked adversarially against the source file
  (statements (A)–(D), ranges, and each step), and numerically with
  exact integer arithmetic: the tower congruence for $r=9,11$,
  $p=5,7$, $t=1,2$, $n=1,2,3$ (valuation $\ge3t$, usually exactly
  $3t$); the decomposition and integrality for $r=9,11$, $N\le12$;
  (A) exhaustively for $n\le14$; (C) for $p=5,7$, $A\le30$; the
  shell sums and moments for $M\le8$; and the piece/$J$ identities
  modulo $p^4$/$p^6$.
- Novelty: no proof for general odd $r$ (in particular odd
  $r\ge9$) was found in the sources checked on 2026-12-30 (OEIS,
  Left to Solve search, GitHub, Zenodo, SSRN, arXiv, Hexagon,
  aiXiv, Figshare, alphaXiv). This is a "not found" statement, not
  a priority claim; unindexed or non-public notes are not excluded.
  The cases $r=3$ (PRs #10575/#68663), $r=5$ (PR #50874, Medrov),
  and $r=7$ (PR #51115) are prior work and are not claimed here.
