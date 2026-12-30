# Adversarial verification of the assembled Sun 1.2(i) manuscript

Date: 2026-12-30
Object: `proof.md` (based on `novelty.md`, `proof-even.md`, `proof-odd.md`,
`attack2.md`, `attack3.md`)

## Verdict

**No internal gaps found.** Accepting the cited results (Sun's half-sum,
Mao's case $p\equiv1\pmod3$, the Pan–Sun reflection congruence,
Mao–Tauraso Theorem 2, Theorem 3, (8), (10) and Lemma 1, the standard
properties of $\Gamma_p$, and the DLMF contiguous relation), the proof is
complete. Novelty, however, is only at the level of **"no proof was
found"** per `novelty.md`, and priority must not be claimed (see below).

## Errors in the earlier notes and their fixes

1. **The false equivalence in attack2 (the key point).** Attack2 §3 claimed
   "the tail is equivalent to $-p\beta_B/3$, so the core identity is
   equivalent to $Q=2\ell u_A$"; this is wrong. The tail is $-pK$, and
   $Q=2\ell u_A$ is equivalent only to $K=u_A/3$, not to the core identity
   $K=u_A(1-\ell\sum_{x\le A}\alpha_x)$. So the evaluation of $S_e(1)$
   alone is insufficient, and $\sum_{x\le A}\alpha_x\equiv2\ell/3$ was
   needed separately. The manuscript proves it anew: reversing the sum,
   $\sum_{x\le A}\alpha_x=\alpha_A\mathcal H$ with
   $\mathcal H={}_2F_1[-A,1;\frac12-A;4]$, the ratio of the terms of $F_1$
   and $\mathcal H$ is $(1-p/2)_y/(1)_y\equiv1\pmod p$, so
   $\mathcal H\equiv F_1\equiv-4\ell u_A/9$, and
   $\alpha_Au_A\equiv d/e\equiv-3/2$ gives the sum $2\ell/3$. This is the
   step newly closed in this assembly.
2. **The Robert multiplication-formula citation in attack3.** Citing
   $D(1/6)$ and $D(5/12)$ via the digit computation for the multiplication
   formula in Robert, p. 371, would leave an unverified citation (the
   Mao–Tauraso paper also does not spell out the computation of $c$). The
   manuscript removes it: the logarithmic duplication identity
   $L(x)+L(x+1/2)-2L(2x)\equiv-2q_p(2)$ is proved directly from
   Mao–Tauraso (8) and harmonic sums (the cases $a\le d-1$, $a=d$,
   $a=d+r$ all checked), and the two special values are derived from the
   closed form of $D(m)$ at integers and a Taylor expansion. The remaining
   $\Gamma_p$ dependencies are local analyticity, the reflection formula,
   and (8), all standard citations.
3. **The constant error in the closed form of $G_1$ in attack2** was
   already corrected in attack3, and the manuscript uses the corrected
   form $(27/64)^\nu(1/2)_\nu^2/((1/4)_\nu(3/4)_\nu)$.

## Zeilberger certificate verification

The certificates for the four identities (2.10)–(2.13) and the contiguous
relation (2.14) were verified independently with SymPy: for the normalized
summand $f_m(k)$, the numerator of the rational identity obtained by
dividing $f_{m+1}(k)-f_m(k)=G(k+1)-G(k)$, $G=Rf_m$, by $f_m(k)$ is $0$ in
every case.

The boundary terms were also checked. The poles of $R$ cancel against
factorial factors: (2.10)–(2.11) have $G\propto1/(A+1-k)!$, (2.12) has
$1/(2\nu+2-k)!$, (2.13) has $1/(2\nu+1-k)!$, and the remaining denominator
factors are odd linear forms in $k$, hence nonzero at integer $k$.
$G(m,0)=0$ comes from the factor $k$. The summation range covers the full
support of $f_{m+1}$, so the telescoping sum is $0$. Initial values:
(2.10)–(2.11) give $1$ at $A=0$, (2.12) gives $1$ at $\nu=0$, (2.13) gives
$1/4$ at $\nu=1$, matching both sides. (2.14) closes via $G(0)=G(A+1)=0$.

The Gauss contiguous relation
$zF'=((c-b)F(a,b-1)+(b-c+az)F)/(1-z)$ was also checked numerically; the
DLMF §15.5 citation suffices.

## Step-by-step adversarial audit

- **Mao–Tauraso Theorem 3:** $m=e=2\nu<d=3\nu-1$ ($\nu\ge2$), $x=1$,
  $x(1-4x)=-3$ a unit, $m'=A$, $y=1/16$. Tail range $k=d+1,\dots,B$,
  $Q=2\ell u_A$, and tail $=-p\ell Q/6=-pu_A/3$ recomputed.
  $H_d+H_e-H_A\equiv3$ hinges on $e=\lfloor p/3\rfloor+1$ with
  $1/e\equiv3$, stated explicitly in the manuscript.
- **Theorem 2:** $S_A$ uses $m=A\ge1$ ($p>5$), $S_e$ uses $m=e\le d$. In the
  $F_2$ expansion, $6A+5=p$, so $F_1$ is needed only modulo $p$ while $F_0$
  is used modulo $p^2$. The coefficients $9(2A+1)/4=3(p-2)/4$ and the
  expansion after dividing by $\nu$ recomputed and agree.
- **Evaluations of $P$ and $R_H$:** $P$ via the $\Gamma_p$ conversion and
  $D(1/6)\bmod p$; $R_H$ via factorials. The factorial identity for $R_H$
  itself is derivable by separating integers coprime to $6$ from odd
  integers, and $R_H/u_A\equiv1$ (including $\binom{p-3}{2A}$) was
  recomputed.
- **The $G_1$ expansion:** $\Gamma_0\equiv2\ell\pmod{p^2}$ comes from the
  ratio $D$ value $2(2/p)$ and the reflection signs (2.5);
  $\Gamma_p(1/4)\Gamma_p(3/4)=\ell(2/p)$ checked against the $p\bmod24$
  table. The $L$-combination $6q_p(2)$ recomputed via the reflection
  $L(1-x)\equiv L(x)$ and two applications of Lemma 2.2. The $q_p(2)$
  cancellation is exact.
- **Digit unit formula:** instead of citing Granville, the factorial unit
  formula is derived directly from Wilson's theorem. The sign
  $(-1)^{v_p}$ rechecked.
- **Even $a$:** classification of minimal-valuation terms, the tight
  comparison in the condition $k\ge m_q$ (why it stops at
  $k_{2b-2}\ge B$), the $g$-sum $-\ell$, and the partial sum
  $-\sum\alpha$ recomputed. The boundary $b=1$ is included.
- **Odd $a\ge3$:** the exclusion of top digit $=d$ in the $v_p=1$
  classification, and why $x_{2b-1}\le A$ alone suffices when $t=B$ (the
  next digit bound is $B>d$), rechecked. For $a=1$ the argument fails
  (tail $-pu_A/3$), as stated in the manuscript.
- **$p=3$:** the range of the reflection citation is the only point of
  caution. Mao's (2.3) is stated in the odd-prime context for
  $k+\ell=p^a$, $0<\ell<p^a/2$, and the restriction $p>3$ appears only in
  his separate Lemma 2.1 (harmonic sums). Numerically, the reflection
  difference has valuation $\ge2$ for $(3,2),(3,3),(3,4)$. The vanishing
  of the digit unit sum rechecked.
- **$p=5$:** the core identities are separated as a direct check, and the
  even/odd reductions hold verbatim at $A=0$. In $D(5/12)$, the odd-$\nu$
  case $m=(11\nu-1)/2\le p-1$ holds only for $\nu\ge3$, so the assumption
  $p>5$ is needed and is reflected in the manuscript.

## Numerical verification (rerun 2026-12-30)

- Core identities $K\equiv u_A/3$, $\sum_{x\le A}\alpha_x\equiv2\ell/3$,
  and the evaluations of $S_A(1/16)$, $S_e(1)$: hold for all 48 primes
  $p<500$ with $p\equiv5\pmod6$.
- $D(1/6)$, $D(5/12)$ modulo $p^2$: hold for all 11 primes $5<p<100$ with
  $p\equiv5\pmod6$ ($\Gamma_p$ computed via representatives modulo $p^2$).
- The theorem itself: agreement modulo $p^2$ at
  $(p,a)=(3,2),(3,3),(3,4),(3,5),(5,2),(5,3),(5,4),(5,5),(11,2),(11,3),
  (17,2),(17,3),(23,2),(29,2)$, and at $(7,1),(7,2),(13,1),(19,2)$ with
  $p\equiv1\pmod3$.
- All five certificates pass symbolic verification (see above).

## Remaining dependencies and cautions

1. **Novelty:** within the search scope of `novelty.md`, no follow-up record
   after Mao and no framing theorem closing the remaining slice was found,
   but the Left to Solve item page was not directly opened and one OpenAIRE
   citation of Mao was not pinned down. These two should be checked before
   any priority claim; until then, this must not be called a first proof.
2. **Citation dependencies:** Sun's half-sum, Mao's case $p\equiv1\pmod3$,
   the Pan–Sun reflection congruence, Mao–Tauraso Theorem 2, Theorem 3,
   (8), (10) and Lemma 1, local analyticity and the reflection formula for
   $\Gamma_p$, and the DLMF contiguous relation. The manuscript cites these
   explicitly; every other step is proved inside the manuscript.
3. The author name in the manuscript is Hoechang Ray Kim, per instructions.
