# Adversarial Verification of the Liu 6.1 B Branch

Date checked: 2026-12-29. Targets: `proof-b.md`, `t-identities.md`, `t13.md`, `numeric.md`.

## Conclusions First

- **No fatal mathematical error or counterexample was found.** The expansions,
  the collapse of the $k$ sum, and the key computations for T1·T2·T3 all
  appear to be correct.
- However, **the current four documents alone do not constitute a complete
  proof.** The gaps are mainly (1) omission of the derivation of the
  digit-splitting expansions, (2) insufficient grounds for citation (iv), the
  integrality of the $\psi_p$ Taylor expansion, and (3) omission of short
  justifications for boundary cases and integrality of coefficients.
- In particular, (iv) does not follow from "local analyticity" alone. But the
  specific cases actually needed can be replaced by elementary step sums as
  below, so it can be repaired.
- Probability of success: **99% or more that the claim itself is true**
  (extensive numerical verification), **about 90–95%** that the repairs below
  complete the B branch proof, and **about 65–75%** that the current
  manuscript would be accepted as a complete proof without modification.

Independent numerical recheck (not a proof): the second difference of the
$\psi_p$ step sum,
$\psi_p(a+hp)-\psi_p(a)-h(\psi_p(a+p)-\psi_p(a))\in p^2\mathbb Z_{(p)}$
($h=2,3$), was checked for $p\le31$ and various rational $a$, and the
diagonal-term ratio and the exact ratio formula were each rechecked in small
ranges. There were no failures.

## Step-by-Step Verdicts

| Step | Verdict |
|---|---|
| $K=pk+t$ band decomposition, valuation | Correct. Cases need to be made explicit (item 2 below) |
| Diagonal term, band I next term, band II expansions | Formulas correct. Derivations are only sketches (item 1 below) |
| Collapse of $M_1,M_2$ and assembly of coefficients | Correct. The definition of $\sigma_1$ presupposes T1 mod $p$ |
| T2 (Legendre generating function + Bernoulli) | Correct. Only the citations of standard facts need tidying |
| Key identity (★): shift, $V$ lemma, boundary | Correct. The scope of the $\psi_p$ citations needs tidying |
| T1 via the $F(x)$ periodicity trick | Correct |
| T3 via the derivative of $\Theta(\varepsilon)$ + $\sum P_t/t^2=-2H_m^2$ | Correct. The part using (iv) can be replaced (item 3 below) |

## Gap 1: The Derivations of the Expansions Are Not in the Documents

`numeric.md` §2 and `proof-b.md` present the expansions and check them
numerically, but the derivations are at the level of "just plug it in". The
following must actually be written out.

- The exact ratio formula: it comes out immediately by applying
  $m!=p^{\lfloor m/p\rfloor}\lfloor m/p\rfloor!\,F(m)$ to the three
  factorials. At that point, one must first say that when the term exists,
  $a\ge c$ ($3t\le ap$), so that $(a-c)!$ makes sense.
- $F(mp+r)\equiv((p-1)!)^m r!(1+mpH_r)\pmod{p^2}$: for each block one must use
  $\prod_{r<p}(qp+r)\equiv(p-1)!(1+qpH_{p-1})$ and
  $H_{p-1}\equiv0\pmod p$.
- Cancellation of the Wilson quotient: inserting the expansion
  $\prod_{i=1}^{3t-1}(p-i)\equiv(-1)^{3t-1}(3t-1)!(1-pH_{3t-1})\pmod{p^2}$ of
  $(p-3t)!$ and $H_{p-3t}\equiv H_{3t-1}\pmod p$, $w$ indeed cancels and
  $a(q_3-H_{3t-1})-3kH_t$ comes out (confirmed by direct computation).
  The band II sign must also come from the Wilson relation between
  $(2p-3t)!$ and $(3t-p-1)!$.
- Diagonal term: the form cited must be made exact. What is needed is not
  the difference form but the ratio form
  $\binom{ap}{bp}/\binom{a}{b}=1+O(p^{3+v_p(ab(a-b))})$ ($p>3$, $a>b>0$,
  Jacobsthal–Ljunggren). The citation of "Gorodetsky Lemma 4.1" in
  `proof-b.md` is unverified, so it is safer to replace it with this
  classical result.
  Factors with $b=0$ or $b=a$ ($k=0$, $a=0$) have ratio trivially $1$ and
  must be mentioned separately.

## Gap 2: Insufficiently Explicit Case Distinctions (Not Omissions)

- For $k>n/3$ there is also no term on the $u_{np}$ side ($3(pk+t)\le np$ is
  impossible), so a statement is needed that the sum is restricted to
  $k\le n/3$.
- If $a=0,1$ there is no band II term, consistent with $a(a-1)=0$, and if
  $a=0$ there is no band I either.
  If the expansions are written uniformly for all $a$, the $v_p(a)$ case
  distinction in `proof-b.md` becomes unnecessary. If it is kept, one must
  state explicitly that the cancellation in the case $v_p(a)=1$ is the same
  as T1 mod $p$ (currently it only says it is the mod $p$ part of (A)).
- If $n=1$, the definition $u_0=1$ is needed, and the convention
  $T(N,K)=0$ ($3K>N$) is used in the case $a=0$ of $aT(n,k)=3nT(n-1,k)$.
- A base-$p$ digit (or representative) convention for $q_3,r_3$ must be fixed
  for $(A_m-q_3)/p$ and $\sigma_1=(S_1-q_3)/p$ to be well defined.
  The notation $Q=(3^{p-1}-1)/p$ and $q_1=Q\bmod p$ in `proof-b.md` hides the
  relation $\ell=\sigma_1-r_3$ and is easy to confuse.
  The correspondence itself between (A)(B)(C) and T1·T2·T3 is correct.
- It would be good to check once that Wolstenholme,
  $\sum_{t<p}1/t^2\equiv0$, Bernoulli $n=3$, Glaisher, and $\log/\exp$ all
  hold also for $p=5$.

## Gap 3: Integrality of the $\psi_p$ Taylor Expansion (iv) — the Weakest Citation

From (iii) in `t13.md` §0, "$\Gamma_p$ differentiable, $\psi_p$ continuous",
alone, neither the existence of $\psi_p'$,
$\psi_p(\mathbb Z_p)\subset\mathbb Z_p$, nor
(iv) $\psi_p(x+ph)\equiv\psi_p(x)+ph\psi_p'(x)\pmod{p^2}$ follows.
Local analyticity alone is also insufficient: for example
$f(x)=((x-a)/p)^p$ is analytic and takes $\mathbb Z_p$ values on
$a+p\mathbb Z_p$, with $f'(a)=0$, but
$f(a+p)=1\not\equiv f(a)\pmod{p^2}$.
That is, (iv) is a coefficient estimate specific to $\Gamma_p$
(Morita–Barsky type), and without pointing to the exact theorem number in
the literature it is hard to have it accepted as a citation.
The current state, with Washington §5 or Robert written down as
"candidates", is incomplete.

Fortunately, **what is needed is not all of (iv).** It can be replaced by the
step sum obtained from the functional equation,
$\psi_p(a+N)-\psi_p(a)=\sum_{j<N}f(a+j)$
($f(x)=1/x$ if $x$ is a unit, $0$ if $x\in p\mathbb Z_p$).

- Boundary case $u\in p\mathbb Z_p$: for an integer $k\ge0$,
  $\psi_p(kp)-\psi_p(0)=\sum_{q<k}\sum_{r=1}^{p-1}1/(qp+r)
  \equiv\sum_q[H_{p-1}-qpH_{p-1}^{(2)}]\equiv0\pmod{p^2}$
  (Wolstenholme + $H_{p-1}^{(2)}\equiv0\pmod p$).
  Since the $kp$ are dense in $p\mathbb Z_p$ and $\psi_p$ is continuous
  (locally analytic), $\psi_p(u)-\psi_p(0)\in p^2\mathbb Z_p$.
  The integrality of $\psi_p(0)$ itself is not needed (it cancels in the
  combination).
- $\Theta(p)\equiv\Theta(0)$ for T3: all that is needed is
  $[\psi_p(1/3+p)-\psi_p(1/3)]+[\psi_p(2/3+p)-\psi_p(2/3)]
  -2[\psi_p(1+2p)-\psi_p(1)]\in p^2\mathbb Z_p$.
  Pairing $A=j+1/3$ with $p-A$ in the first two sums gives
  $1/A+1/(p-A)\equiv-p/A^2\pmod{p^2}$, and
  $\sum_{j}1/(j+1/3)^2$ (excluding the singular term) is
  $9\sum_{r=1}^{p-1}1/r^2\equiv0$ mod $p$, so the whole is $0\bmod p^2$.
  The last sum is $\sum_{r<p}[1/r+1/(p+r)]\equiv2H_{p-1}-pH_{p-1}^{(2)}
  \equiv0\pmod{p^2}$. $\psi_p'$ is not needed at all.

Hence it is safe to reduce the citations to "$\Gamma_p$ locally analytic
(Morita–Barsky), the functional equation, and the reflection formula" and
delete (iv). Differentiability of $\Gamma_p$ suffices to obtain
$\psi_p(x)=\psi_p(1-x)$ by differentiating the reflection formula.

## Gap 4: Places Missing Short Justifications (All Can Be Filled)

- The shift formula in (★): at exceptional $a$ with $b+t-1=0$, termwise
  division is impossible, so a statement is needed that it extends as a
  polynomial/rational-function identity.
- The expansion of $V(a,1+\delta)$ and the $\mathbb Z_p$ coefficients of
  $\Theta(\varepsilon)$:
  one must show in one line that the coefficients of the inverse series of
  the denominators $(1+\delta)_t$, $(1+2\varepsilon)_t$ lie in
  $\mathbb Z_{(p)}$ (only factors with $j<p$ appear).
- State explicitly that the Chu–Vandermonde application for $V(-s,c)=0$ is
  under the condition that $(c)_s$ is a unit.
- State explicitly that $W(s)=S'(-s)+W(-s)$ is a comparison of coefficients
  in the $\delta$ expansion.
- Generating-function integrals ($A_m,B_m,\sum P_t/t^2$): sources are needed
  for the interchange of integration order, the branch of the substitution
  (computation on the real interval $0<t<1$), the reflection formula for
  $\mathrm{Li}_2$, and
  $\sum H_m^2x^m=[\mathrm{Li}_2(x)+(\log(1-x))^2]/(1-x)$.
  The computations themselves were directly recomputed and all confirmed
  correct.
- Bernoulli in T2: it suffices to state explicitly the reason
  $B_{p-2}(x)\in\mathbb Z_{(p)}[x]$
  (von Staudt–Clausen, $j\le p-2$), the case $k_r=0$ of Faulhaber, and a
  citation for the duplication formula.
- Glaisher's $H_{\lfloor p/3\rfloor}\equiv-\frac32q_p(3)\pmod p$ can be
  cited as a standard result, but a source must be attached.

## Suggested Order of Repairs

1. Replace the derivation of the expansions at the location of `numeric.md`
   §2 with a complete proof
   (the exact ratio formula, the $F$ expansion, the Wilson cancellation, the
   Jacobsthal ratio form for the diagonal term).
2. Delete (iv) from `t13.md` §0 and replace the boundary and §3 with the step
   sum argument above.
   Limit the citations to Morita–Barsky local analyticity + the functional
   equation + the reflection formula.
3. Add the explicit cases ($k$ range, $a<c$, $n=1$, the $q_3/r_3$ convention)
   and the one-line justifications of Gap 4.
4. Mark `proof-b.md` as the old version (A)(B)(C) document, or replace it
   with the T1·T2·T3 documents.

After these repairs, the remaining risk is only the exact sourcing of the
standard citations, so the probability of completion is put at 90–95%.
