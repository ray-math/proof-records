# $3n+4$ rich lines through $n^2$ points for every even $n\ge 6$

Hoechang Ray Kim · 1 Jan 2027

Hand proof and exact integer computation. This note has not had human refereeing. Separate Lean checks cover $n=32$, every even $n\le 200$, and $T_n(n^2)\ge 3.01n$ for all sufficiently large $n$ (no explicit threshold, and by a different argument from §3 below); they are not included here and do not amount to a Lean proof of the theorem. The remaining even $n$ rest on the argument and computation in this note. The scope of the independent checks is recorded in [verify.md](verify.md), and the novelty search in [novelty.md](novelty.md).

## Result

**Theorem.** For every even $n\ge 6$, one can place $n^2$ distinct points and at least $3n+4$ distinct lines in the real plane so that each of the lines passes through at least $n$ of the points.

| Range | Ground |
|---|---|
| $n=6,8,10,12$ | Cases first given by [Bhargava](https://arxiv.org/abs/2612.44130); rational-coordinate placements of our own were found on 31 Dec 2026 and checked in Lean (separate record, not included here) |
| $14\le n\le 80$, and $132,134,136$ | Points and lines placed explicitly and counted. `code/check_014_all.py small` |
| Remaining even $82\le n\le 20000$ | Orbit-wise integer computation for a lattice placement. `code/check_014_all.py shell` |
| $n\ge 20000$ (odd $n$ included) | The proof below and an integral box computation. `code/check_014_all.py mean` |

**Corollary.** If $T_n(n^2)$ is the maximum number of such lines, then $\liminf T_n(n^2)/n\ge 3.05$.

The theorem answers Problem 3 in [Bhargava, §12](https://arxiv.org/abs/2612.44130) affirmatively, and the corollary answers Problem 1 (are there infinitely many $n$ with $T_n(n^2)\ge cn$ for some constant $c>3$?) and Problem 2 (is $T_n(n^2)-3n$ unbounded?) affirmatively. According to the same paper, Erdős expected Sah's constant $3$ to be best possible. The known upper bound is $4.48n$. If correct this is a large claim, so it should not be quoted as established before human refereeing.

As in the original definition, $T_n(n^2)$ counts lines through **at least** $n$ points; a line may pass through more. The stronger question with exactly $n$ points on each rich line and none on more is not addressed.

## 1. Idea

Earlier constructions used regular polygons on a conic, and for curves of bounded degree $3n+O(n^{5/6})$ is the limit (Bhargava, Theorem 1.10). Here the curve is dropped and **primitive vectors of a lattice in $\mathbb R^3$** are used instead. A pair $\pm v$ of primitive vectors is read as a line $v^\perp$, and a rank-2 saturated sublattice $\Lambda$ (see §2) is read as a point. The point $\Lambda$ lies on the line $v^\perp$ exactly when $v\in\Lambda$. The more primitive vectors $\Lambda$ contains, the more lines share that one point.

It is essential to use only vectors whose length lies between $T/2$ and $T$. Including short vectors makes it too expensive to fill their lines with points. Numerically the full ball overshot $n^2$, while the shell came in under $n^2$.

## 2. The placement

Fix a covolume-1 lattice $\Gamma\subset\mathbb R^3$ and $T>0$.

- $A=\{x: T/2<|x|\le T\}$. $L$ is the set of primitive vectors of $\Gamma$ lying in $A$, with $\pm$ identified, and $K=|L|$.
- $\Lambda$ ranges over the rank-2 **saturated** sublattices of $\Gamma$, i.e. $\Lambda=\Gamma\cap\operatorname{span}\Lambda$; equivalently $\Lambda$ is the set of lattice points in a plane through the origin, so $\Lambda$ is uniquely determined by its plane. (Saturation matters: without it several sublattices could share one plane and the counting below would collapse.) $r(\Lambda)$ is the number of elements of $L$ contained in $\Lambda$.
- $\theta$ is a symmetric $10\times10$ matrix with entries in $[0,1]$; $\theta(p,q)$ is indexed by the decile of the shell thickness containing the lengths of $p$ and $q$. The values are in [code/all-even.json](code/all-even.json). Values on decile boundaries form a null set and do not affect any integral below.
- $y(\Lambda)$ is $1$ if $r(\Lambda)\ge3$, is $\theta(p,q)$ if $r(\Lambda)=2$ and $\Lambda\cap L=\{p,q\}$, and is $0$ if $r(\Lambda)\le1$. Each $\Lambda$ is chosen independently with probability $y(\Lambda)$; the chosen ones form the set $S$. Since $y=0$ when $r\le1$ and an $\Lambda$ with $r\ge2$ is determined by a pair from $L$, $S$ is finite.

This is the dual projective plane: points are the planes $\Lambda$, lines are the sets of planes containing a given $v$ (with $\pm v$ giving the same line), and incidence is exactly $v\in\Lambda$.

Let $c(p)$ be the number of chosen $\Lambda$ containing $p\in L$. If $c(p)<n$, add $n-c(p)$ further points lying only on the line $p^\perp$ (possible since the line is infinite and only finitely many points and other lines must be avoided). If $K<3n+4$, add $3n+4-K$ new lines, each with $n$ points of its own. The total number of points needed is

$$C=|S|+\sum_{p\in L}(n-c(p))^++n(3n+4-K)^+,$$

which is an upper bound on the number actually placed (counting the new lines' points separately is wasteful, not incorrect). If $C\le n^2$, add points on no line to reach exactly $n^2$. Finally send a line avoiding all finitely many points to infinity; incidence is preserved, and no rich line coincides with the line at infinity since each carries at least $n$ points. This gives a placement in the real plane.

Now choose $\Gamma$ by the Haar probability measure on $SL_3(\mathbb R)/SL_3(\mathbb Z)$, and $S$ at random as above. $C$ is an integer, so **if $\mathbb E\,C\le n^2$ then some placement has $C\le n^2$**. What remains is an upper bound for $\mathbb E\,C$.

## 3. Mean values used

Write $\zeta=\zeta(3)$.

**(a) Siegel.** $\mathbb E\sum_{v}f(v)=\frac1{\zeta}\int f$, the sum over primitive vectors of $\Gamma$. Hence $\mathbb E K=\frac{1}{2\zeta}\mathrm{vol}(A)=k\,T^3$ with $k=\frac{7\pi}{12\zeta}$, using $\mathrm{vol}(A)=\frac{4\pi}{3}(1-\frac18)T^3=\frac{7\pi}{6}T^3$ and dividing by $2$ for the $\pm$ identification.

**(b) Rogers.** In dimension 3, $\mathbb E\bigl(\sum_vf(v)\bigr)^2=\bigl(\frac1\zeta\int f\bigr)^2+\frac1\zeta\int f(x)(f(x)+f(-x))\,dx$ for primitive vectors: independent pairs give the first term, and by primitivity the only dependent pairs are $w=\pm v$, giving the second. Putting $f=1_A$ and using $\sum f=2K$ gives $\mathrm{Var}\,K=\frac1{2\zeta}\mathrm{vol}(A)=\mathbb E K$.

**(c) Fixing one vector.** $\mathbb E\sum_v\Phi(v,\Gamma)=\frac1\zeta\int\mathbb E\,\Phi(v,\Gamma_v)\,dv$, where $\Gamma_v$ is drawn from the invariant probability measure given by the stabilizer of $v$ among lattices having $v$ as a primitive vector; the stabilizer is $SL_2(\mathbb R)\ltimes\mathbb R^2$ with lattice $SL_2(\mathbb Z)\ltimes\mathbb Z^2$. (When $\Phi$ also depends on the random choice of $S$, condition on $\Gamma$ first.) In concrete terms:

- The projection $M$ of $\Gamma_v$ to $v^\perp$ is a 2-dimensional lattice of covolume $1/|v|$ (the fibre has length $|v|$ and the total covolume is $1$), with Haar-distributed shape.
- The lifts are governed by a homomorphism $\varphi:M\to\mathbb R/\mathbb Z$: a vector $m\in M$ lifts to height $\varphi(m)$ in units of $|v|$ along $v$. The homomorphism $\varphi$ is uniform and independent of $M$. (If a basis of $M$ is fixed and $\varphi$ is recorded as $t\in(\mathbb R/\mathbb Z)^2$, then $\varphi(m)=t\cdot m$ where $m$ denotes the **integer coordinates of $m$ in that basis**, not its Euclidean coordinates.)
- Saturated $\Lambda$ containing $v$ correspond bijectively to pairs $\pm m$ of primitive vectors of $M$ (take the preimage of the projection). Write $s(m)=\varphi(m)$. Then $s(m)$ is uniform, and for $m'\ne\pm m$ the pair $(s(m),s(m'))$ is **pairwise** independent: $m,m'$ are linearly independent, so $\varphi\mapsto(\varphi(m),\varphi(m'))$ is a surjective homomorphism of tori (its dual map is injective), whatever $|\det(m,m')|$ is. Three or more are not mutually independent in general ($m_3=m_1+m_2$ gives $s(m_3)=s(m_1)+s(m_2)$); only pairwise independence is used below.

Write $|v|=\rho T$ and $|m|=uT$. Then $\Lambda$ is congruent to $T$ times the lattice generated by $(\rho,0)$ and $(s\rho,u)$ with $s=s(m)$; shifting $s$ by an integer gives the same lattice and $s\mapsto-s$ is a mirror image. By saturation, primitivity in $\Gamma$ agrees with primitivity in $\Lambda$, so $r$ is determined by $\Lambda$ alone, and $\theta$ sees only length deciles; hence $y$ and $r$ are functions of $(\rho,u,s)$. Put $h(\rho,u)=\int_0^1y\,ds$; by the mirror symmetry only $0\le s\le\frac12$ needs to be examined. If $\Lambda$ contains any element of $L$ besides $v$, its projection is a nonzero multiple of $m$ of length at most $T$, so $u\le1$.

The 2-dimensional Siegel formula (primitive density $1/(\zeta(2)\cdot\mathrm{covol}\,M)=|v|/\zeta(2)$, halved for $\pm$ pairs, $\zeta(2)=\pi^2/6$) gives, for any $g\ge0$,

$$\mathbb E\sum_{\pm m}g(|m|/T)=\frac12\cdot\frac{1}{\zeta(2)}\cdot|v|\int_{\mathbb R^2}g=T^3\,\frac{6}{\pi}\rho\int_0^\infty g(u)\,u\,du.\tag{1}$$

**(d) A 2-dimensional variance bound.** $\mathrm{Var}_M\sum_{\pm m}g(|m|)\le2\,\mathbb E\sum_{\pm m}g(|m|)^2$.

*Proof.* Rescale to covolume 1 (the same argument works for any covolume). Writing the lattice as $z$ in the upper half-plane, $\sum_{\pm m}g(|m|)=\sum_{\gamma\in\Gamma_\infty\backslash PSL_2(\mathbb Z)}\psi(\mathrm{Im}\,\gamma z)=:E(z|\psi)$ with $\psi(1/u^2)=g(u)$. Suppose first that $\psi$ is smooth and compactly supported in $(0,\infty)$. With $\Psi(w)=\int_0^\infty\psi(\eta)\eta^{-w-1}d\eta$, shifting the Mellin contour to $\mathrm{Re}\,w=\frac12$ picks up the residue at $w=1$, which is the mean, and the cuspidal component vanishes since its unfolding inner product is $0$:

$$E(z|\psi)=\text{mean}+\frac1{2\pi}\int_{\mathbb R}\Psi(\tfrac12+i\tau)E(z,\tfrac12+i\tau)\,d\tau.$$

Unfolding the inner product of the second term against $E(\cdot|\psi)$ and inserting the constant term $\eta^{1/2+i\tau}+\phi(\frac12+i\tau)\eta^{1/2-i\tau}$, with measure $dx\,d\eta/\eta^2$, gives

$$\|E(\cdot|\psi)-\text{mean}\|^2=\frac1{2\pi}\int\bigl(|\Psi(\tfrac12+i\tau)|^2+\phi(\tfrac12+i\tau)\Psi(\tfrac12+i\tau)^2\bigr)d\tau\le\frac{2}{2\pi}\int|\Psi(\tfrac12+i\tau)|^2d\tau=2\int_0^\infty\psi^2\frac{d\eta}{\eta^2},$$

where the $\phi\Psi^2$ integral is real by the symmetry $\tau\mapsto-\tau$, the inequality uses $|\phi(\frac12+i\tau)|=1$, and the last equality is Plancherel. Passing to the probability measure multiplies both sides by $3/\pi$, and unfolding gives $\mathbb E\,E(z|\psi^2)=\frac3\pi\int\psi^2\eta^{-2}d\eta$, which is the claim. For general bounded $g$ supported in $u\le u_0$, $\psi$ lives on $[u_0^{-2},\infty)$, where the measure $\eta^{-2}d\eta$ is finite; so $\psi$ can be approximated in $L^2(\eta^{-2}d\eta)$, hence also in $L^1$, by smooth compactly supported $\psi_j$ supported in a slightly larger fixed interval (truncation and mollification; the spectral argument allows signed $\psi_j$). By (1), $E(\cdot|\psi_j)\to E(\cdot|\psi)$ in $L^1$, so along a subsequence there is pointwise convergence and Fatou's lemma passes the left-hand side to the limit; and the right-hand side converges too, since $\mathbb E\sum g_j^2\to\mathbb E\sum g^2$ by the $L^2$ convergence of $\psi_j$ and unfolding. ∎

**(e)** If $X$ has mean $-\delta$ and variance $V$, then $\mathbb E X^+=\frac12(\mathbb E|X|-\delta)\le\frac12(\sqrt{V+\delta^2}-\delta)$, which increases in $V$ and decreases in $\delta$ (also for $\delta<0$).

## 4. Bounding the expectation

Use (c) and (1) to measure the mean and variance of $c(v)$ for $v\in L$ with $|v|=\rho T$.

- The mean is $\mu(\rho)T^3$ with $\mu(\rho)=\frac6\pi\rho\int_0^1h\,u\,du$, since $\mathbb E[c(v)\mid M]=\sum_{\pm m}h$.
- For the variance, fix $M$. The indicators $I_m$ of the pairs $\pm m$ being chosen satisfy $\mathbb P(I_m=1\mid M)=h(\rho,u)$, and for $m'\ne\pm m$, pairwise independence of $(s(m),s(m'))$ together with the independent choice of each $\Lambda$ gives $\mathbb E[I_mI_{m'}\mid M]=hh'$; so the indicators are pairwise uncorrelated (not mutually independent, and that is all that is needed) and $\mathrm{Var}(c(v)\mid M)=\sum_{\pm m}(h-h^2)$. The conditional mean $\sum_{\pm m}h$ has variance at most $2\,\mathbb E\sum h^2$ by (d). Adding the two contributions, $\mathrm{Var}\,c(v)\le\nu(\rho)T^3$ with $\nu(\rho)=\frac6\pi\rho\int_0^1(h+h^2)u\,du$.
- Count $|S|$ by splitting each chosen $\Lambda$ equally among the elements of $L$ it contains, with weight $1/r(\Lambda)$ each (chosen $\Lambda$ have $r\ge2$; read $y/r$ as $0$ when $r\le1$, where $y=0$). Applying (c) to the sum over $p\in L$ brings in a factor $\frac12$: the Palm formula in (c) sums over all primitive $v$, while $L$ identifies the pair $\pm v$, which contribute equally. Hence, averaging $y/r$ over $s$, then over $M$ by (1), then over $v$ with density $\frac1{2\zeta}$ on $A$,
$$\mathbb E|S|=T^3\int_{1/2}^1\frac{2\pi\rho^2}{\zeta}\,T^3\frac6\pi\rho\int_0^1\!\!\int_0^1\frac{y}{r}\,ds\,u\,du\,d\rho,$$
where the $2\pi\rho^2$ (rather than $4\pi\rho^2$) is exactly that factor of one half.

Fix $\kappa>3$ and choose $T$ so that $kT^3=\kappa n$. With $q=\frac{6}{\pi k}=\frac{72\zeta}{7\pi^2}$ and $dm=\frac{24}7\rho^2d\rho$ (mass $1$ on $[\frac12,1]$), (e) gives

$$\frac{\mathbb E\,C}{n^2}\le\kappa^2q\int\!\rho\!\iint\frac yr\,u\,ds\,du\,dm+\kappa\int\frac{\sqrt{V_\rho/n+\delta_\rho^2}-\delta_\rho}{2}dm+\frac{\sqrt{\kappa/n+D^2}-D}{2},\tag{2}$$

$$\delta_\rho=q\kappa\rho\int h\,u\,du-1,\qquad V_\rho=q\kappa\rho\int(h+h^2)u\,du,\qquad D=\kappa-3-\frac4n.$$

For fixed $\kappa$ the right side of (2) decreases as $n$ grows: the first term is constant ($h,y,r$ are scale-invariant), the second decreases through $V_\rho/n$, and the third decreases both through $\kappa/n$ and through $D$ increasing. Therefore **if the right side is at most $1$ at $n=20000$, every $n\ge20000$ is done.**

## 5. The computation at $n=20000$

Take $\kappa=3.02$. The $\rho$ range is split into $1600$ intervals, and $(u,s)$ into rational boxes (minimum width $1/4096$ in $u$ and $1/8192$ in $s$ for the $y$ and $y/r$ bounds; the variance bound uses coarser bands). On each box the range of $(i+sj)^2\rho^2+j^2u^2$ for candidate primitive vectors $((i+sj)\rho,ju)$, $\gcd(i,j)=1$, $j\ge1$, together with the base vector $(1,0)$, is computed in integers and compared against $1$ and $\frac14$, giving a count of vectors certainly in the shell and a count of vectors possibly in the shell. All values of $r$ consistent with the box are allowed, producing a lower and an upper bound for $y$ and an upper bound for $y/r$; where $u<\frac1{64}$ only $0\le y\le1$, $y/r\le\frac12$, $h+h^2\le2$ are used. [code/mean_014.cpp](code/mean_014.cpp) outputs integer sums and [code/check_014_all.py](code/check_014_all.py) finishes (2) in rational arithmetic, replacing $\pi$, $\zeta(3)$ and square roots by rational upper and lower bounds in the correct directions.

| Chosen points | Filling points | Points on added lines | Total |
|---:|---:|---:|---:|
| 0.97117 | 0.02555 | 0.00175 | **0.99847** |

The unit is $n^2$; the exact rational total is $0.9984719197<1$. Hence every $n\ge20000$ is done. ∎

The corollary comes from $\kappa=3.05$: as $n\to\infty$ the right side of (2) is at most $0.99704$ (exactly $0.9970358661$ by the same rational computation). Here $\mathbb E K=3.05n$ and $\mathrm{Var}\,K=\mathbb E K$; replacing the target $3n+4$ in the third term of (2) by $(3.05-\varepsilon)n$ leaves the argument intact, the third term then tending to $0$, and integer rounding is absorbed into $\varepsilon$. The construction works for odd $n$ as well, so the $\liminf$ is over all $n$.

## 6. The finite range

**From $82$ up.** Take $\Gamma=\mathbb Z^3$ and $L=\{\pm v: a<|v|^2\le R\}$, and choose deterministically instead of at random: take every $\Lambda$ with $r\ge3$, and for $r=2$ take or reject whole orbit pairs under the group of coordinate sign changes and permutations, taking a pair only if neither of its two lines then exceeds $n$ points. Fill each line's remaining deficit separately. Since $L$ and the selection rule are invariant under the group, only orbit representatives need to be counted. One shell $(a,R]$ covers an interval of $n$; [code/shell_014.cpp](code/shell_014.cpp) does the counting in integers and asserts $|L|\ge3n+4$ and total points $\le n^2$ for each even $n$ in its interval. The $101$ shells and their $n$-intervals are listed in [code/all-even.json](code/all-even.json); their union is exactly the even $82\le n\le20000$ with $132,134,136$ removed. A second, independently written checker, [code/shell_014_review.cpp](code/shell_014_review.cpp), groups planes by a different method and selects orbit pairs in a different order.

**$14$ to $80$, and $132,134,136$.** Here the quadratic form is varied: $L=\{\pm v: a<q(v)\le b\}$ for a form $q$ given per $n$ in the data file. All $n^2$ points are built in integer projective coordinates, and a separate verification function recounts from the statement alone: distinctness of points and lines, their numbers, and incidences, plus the existence of a line at infinity avoiding all points. For example $n=32$ gives $1024$ points and $100$ lines. The construction heuristic may be truncated or suboptimal without affecting validity, because the verifier checks the final placement directly.

**$6,8,10,12$.** These are not covered by the code here. They were first given by Bhargava; rational-coordinate placements of our own were checked in Lean on 31 Dec 2026 (separate record). The fact that $3n+4$ is attainable at these four values is itself Bhargava's result.

## Checks and limitations

- Reproduction: `python3 code/check_014_all.py all` from this directory, or `small`, `shell`, `mean` separately. Reported timings on 4 cores: about 15 seconds, 20 minutes, 1 minute.
- What was independently checked, and what was not, is itemized in [verify.md](verify.md). In particular: the `mean` and `small` computations were rerun in full in review, but the full `shell` computation over all $101$ shells was **not** rerun; only samples were, together with a check that the shell intervals cover the claimed range. There has been no human refereeing.
- (a)–(c) are the known formulas of Siegel (1945) and Rogers (1955), used in their standard form without re-reading the originals. The constant term of the Eisenstein series and $|\phi(\frac12+i\tau)|=1$ in (d) are likewise standard facts.
- For $n\ge20000$ the proof gives existence only, not an explicit lattice.

## Novelty

No earlier proof of this claim was found; see [novelty.md](novelty.md) for the search and its gaps. The closest prior results are Elkies' $3n+3$ for every even $n>2$, Sah's constant $3$, and Bhargava's $3n+4$ or more in certain congruence classes and for even $6\le n\le30$, with all even $n$ and any constant $>3$ left as open problems there. This is a "no proof found" statement, not a priority claim.
