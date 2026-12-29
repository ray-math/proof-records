# Adversarial Verification of the Sun Conjecture 22 Proof for General Odd $n$

Verification target: `proof.md`
Source: iis:2612.01590, https://isitsolved.com/journal/2612.01590/a-proof-of-swishers-k-3-supercongruence
(Version 2; read all of §7 and (3.1) of §3, which Lemma 7.2 uses, directly)

## Verdict

**Pass. No hole or counterexample was found.** In particular, the key claim —
that the proof of Lemma 7.5 of the note (the midpoint estimate) does not use
the restriction $n=p^{r-1}$ — is true. That proof holds verbatim for an
arbitrary positive integer $n$ (even the oddness condition is unnecessary for
the estimate), and the conclusion is
$v_p(Q_n(n/2))\ge 5+3v_p(n)$. The Lemmas 7.2·7.4 depended on were also
confirmed to hold as stated for $p\ge7$ by following the proofs in the source
line by line. All the points below are compressions that can be filled in
with added explanation, not errors that shake the conclusion.

Probability of success: the 85–90% in `proof.md` (including the possibility
of error in the lemmas) is now an underestimate.
After the independent reading of the lemmas, the mathematical proof itself
should be regarded as complete, and the residual risk is about the level of
the compressed exposition of the Tate algebra formalism (about 98%).
Novelty and priority are outside the scope of this verification.

## 1. Reading of Lemma 7.2 (the $\kappa=5$ Expansion)

$\mathcal L(X)=\sum_{k\ge1}(-1)^{k-1}p^kH_kS_k(X)/k$,
$H_k=\sum_{i<p}i^{-k}$, $S_k$ the power-sum polynomial.

- **Valuation of coefficients.** Since
  $S_k(X)=\sum_i\{k\brace i\}(X)_{i+1}/(i+1)$, the valuation of the
  coefficients of $S_k$ is at least $-\lfloor\log_p(k+1)\rfloor$. The
  valuation of the $k$-th term is at least
  $\nu_k=k-v_p(k)-\lfloor\log_p(k+1)\rfloor+v_p(H_k)$.
  $v_p(H_1)\ge2$ comes from §3 (3.1), but even looking only at the case
  $j=p$, the substitution $i\mapsto p-i$ gives
  $2H_1\equiv-pH_2-p^2H_3\pmod{p^3}$, and
  $v_p(H_2),v_p(H_3)\ge1$ (for $p\ge5$, $p-1\nmid2,3$), so it holds.
  $\nu_1,\nu_2\ge3$, $\nu_3\ge4$, and for $p\ge7$, $4\le k\le8$ directly:
  for $k=4$, $p-1\ge6>4$, so $v_p(H_4)\ge1$ and $\nu_4\ge5$;
  for $k=5$, $\nu_5\ge5$; $k=6,7,8$ give $\ge5,5,7$ respectively
  ($p=7$ is the worst case).
  For $k\ge9$, $\nu_k\ge k-2\log_5(k+1)>5$ and $\nu_k\to\infty$.
  Hence $\mathcal L\in p^3\mathbb Z_p\langle X\rangle$ and the coefficients
  with $j\ge5$ are divisible by $p^5$ ($X^j$ comes only from terms with
  $k\ge4$, since $\deg S_k=k+1$). Correct.
- **Odd function.** For $g=\mathcal L(X)+\mathcal L(-X)$,
  $g(X+1)-g(X)=\log W(X)-\log W(-1-X)$ and $W(-1-X)=W(X)$.
  However, the product identity in the source requires not a termwise
  argument but the rearrangement $i\mapsto p-i$ and the use of
  $(-1)^{p-1}=1$, and this one line is omitted. The conclusion is correct.
  The argument that if $g$ vanishes at all nonnegative integers then $g=0$
  (the lowest-degree term $c_dX^d$ and substituting $X=p^j$,
  $j>v_p(c_d)$) is also correct.
- **$\exp/\log$.** The statement that the formal identities on
  $p\mathbb Z_p\langle X\rangle$ converge thanks to the valuation
  $k-v_p(k!)\to\infty$ is standard, and
  $\exp\log W=W$, $V(X+1)=WV(X)$, $V(-X)=V(X)^{-1}$ all follow.
  The agreement between defining $\log W$ as $\sum_i\log(1+pX/i)$ and
  $\log(1+(W-1))$ is a compression filled in by a formal power series
  identity.
- **Expansion (b).** $\mathcal L'(X)=u_1+3\gamma X^2+p^5X^4g_1(X)$,
  $\rho(X)=1+6\gamma X^3+p^5X^5g_2(X)$ ($p\ge7$) follow immediately from
  oddness and the $p^5$ divisibility of the coefficients with $j\ge5$, and
  the terms of $\exp$ with $k\ge2$ go into $p^6X^6$ and are absorbed.
  The transcription in `proof.md` §1(B) is accurate.
  $\mathcal L'(X+1)-\mathcal L'(X)=p\sum_{i<p}1/(i+pX)$ is also correct by
  differentiation.

Numerical check: summing up to $k\le60$ for $p=7,11,13$ and measuring the
valuations of the coefficients $u_j$ of $\mathcal L$ gives
$v_p(u_1)=v_p(u_3)=3$, $v_p(u_5)=5$ ($p=7$)·$7$ ($p=11,13$), and the even
coefficients agree with 0 at the level of truncation error ($\ge62$). The
tail $k>60$ has valuation exceeding 50, so the small valuations displayed
are exact.

## 2. Reading of Lemma 7.4 (Double-Root Factorization)

For arbitrary $L\ge1$,
$\mathcal B_{pL}(pX)-\rho(X)\mathcal B_L(X)=L^2\binom XL^2Q_L(X)$,
with the coefficients of $Q_L$ of degree $\ge3$ belonging to
$p^5\mathbb Z_p$. Whether $L$ is even or odd, or a prime power, is used
nowhere.

- **Factorization** $\binom{pX}{pj+t}=\binom XjE_j(X)G_{j,t}(X)$: separating
  out the factors that are multiples of $p$, the sign is
  $(-1)^{(p-1)j}=1$ ($p$ odd), so it is exact.
  The $X^d$ coefficient of $E_jG_{j,t}$ is divisible by $p^d$ (each factor
  of $G$ is of the form constant term $\in\mathbb Z_p$ plus
  $pX/$unit). Hence the valuation of the $X^d$ coefficient of
  $(L-1)!^2\mathcal B_{pL}(pX)$ is at least $d-2L+2$, and
  $M:=(L-1)!^2\Delta_L$ is congruent $\bmod p^5$ to a polynomial of degree
  $\le2L+2$.
- **Double roots.** For $0\le a<L$, by Vandermonde
  $\mathcal B_{pL}(pa)=\binom{2pa}{pa}$, $\mathcal B_L(a)=\binom{2a}a$, and
  $\rho(a)$ is that ratio (Lemma 7.3), so $\Delta_L(a)=0$.
  Inserting the derivative
  $\mathcal B_L'(a)=2\binom{2a}a\sum_{a<i\le2a}1/i$
  (differentiating the Vandermonde identity; terms with $j>a$ contribute
  nothing, being double roots) and
  $\rho'(a)/\rho(a)=2p\sum_{pa<v<2pa,\,p\nmid v}1/v$, the terms with
  $i=pi'$ cancel exactly, giving $\Delta_L'(a)=0$. The case $a=0$ is also
  correct, with an empty sum.
- **Division.** This is the most compressed place in the source.
  $\Pi=\prod_{a<L}(X-a)^2$ is monic, so for each $\bmod p^k$ the quotient
  and remainder are unique and compatible in $k$, and coefficientwise
  limits $Q,R$ exist. The reason $Q$ is a Tate series is not stated
  explicitly in the source but follows: for each fixed $k$,
  $Q\bmod p^k$ is a polynomial, so coefficients of sufficiently large degree
  are divisible by $p^k$, which is equivalent to the coefficients tending
  to 0.
  $R$ has degree $<2L$ and $L$ double roots, so $R=0$ (in
  $\mathbb Q_p[X]$, $\Pi\mid R$). By the degree comparison $\bmod p^5$, the
  coefficients of $Q$ of degree $\ge3$ are divisible by $p^5$. The
  conclusion is correct; only supplementary explanation is needed.

Numerical check: for $p\in\{7,11,13\}$,
$L\in\{1,2,3,4,5,6,8,9,10,12\}$ (including even and composite), and all
$0\le a<L$, a total of 180 cases, $\Delta_L(a)=\Delta_L'(a)=0$ was confirmed
by exact rational computation (using the closed formulas above for
$\rho(a),\rho'(a)$).

## 3. Lemma 7.5 / `proof.md` §2: Is There Really No $n=p^{r-1}$ Restriction?

Lemma 7.5 of the source is stated with $m=p^{r-1}$, but each step of the
proof was transferred to general $n\ge1$ and compared. **No step uses that
$n$ is a power of $p$.**

| Step | Fact used | Is $n=p^{r-1}$ needed? |
|---|---|---|
| $Q_n(0)=p^2\sum_{i<pn,p\nmid i}i^{-2}$ | Comparison of $X^2$ coefficients, cancellation of the $i=pj$ terms | No |
| $Q_n(0)=-\mathcal L''(n)$ | Differentiating the difference formula and summing over $X=0,\dots,n-1$, $\mathcal L''(0)=0$ | No |
| $n^2Q_n(0)=-6\gamma n^3+O(p^5n^5)$ | Differentiating Lemma 7.2(b) | No |
| $\Delta_{n+1}$ has a double root at $X=n$ | Applying Lemma 7.4 with $L=n+1$, the factor $(X-n)$ of $\binom{X}{n+1}$ | No |
| $\Delta_{n+1}-\Delta_n=c(X)[E_n^2-\rho]+(X-n)^2h$ | For $t\ge1$, the $u=1$ factor of $G_{n,t}$ is $p(X-n)/(pn+1)$ | No |
| $n^2Q_n(n)=\rho(n)-1$, $n^2Q_n'(n)=\rho'(n)-2(\mathcal L'(n)-\mathcal L'(0))$ | Comparison of value and derivative at $X=n$, cancellation of the $c'(n)$ terms, $E_n(n)=1$, $E_n'(n)=\mathcal L'(n)-\mathcal L'(0)$ | No |
| Midpoint $4Q_n(n/2)=Q_n(0)+3Q_n(n)-nQ_n'(n)+O(p^5n^3)$ | The degree $\le2$ identity + $p^5$ divisibility of coefficients of degree $\ge3$, valuation $\ge5+3s$ of the monomial difference $(k-3+2^{2-k})n^k$ | No |

Detailed points checked:

- $E_n(X)=\exp(\mathcal L(n-X)+\mathcal L(X)-\mathcal L(n))$ holds for an
  arbitrary integer $n\ge0$ by the formula of Lemma 7.3 (grouping
  $v=pj'+i$ and a telescoping product).
  $a_{pn}/a_n=E_n(n/2)=1/\rho(n/2)$ also holds for arbitrary $n$
  (the factors with $i=pi'$ form $a_n$, the rest form $E_n(n/2)$). The
  oddness condition is used only for $a_n=\sigma_nC_n$ and
  $\sigma_{pn}=\varepsilon\sigma_n$.
- All conversions of the $O(p^an^b)$ notation (valuation $\ge a+bs$) are
  correct. E.g.:
  multiplying $\mathcal L''(n)=6\gamma n+O(p^5n^3)$ by $n^2$ gives error
  valuation $5+5s$; multiplying the midpoint error $O(p^5n^3)$ by $n^2$
  gives $5+5s$; after the cancellation $(-6+18-12)\gamma n^3=0$,
  $v_p(4n^2Q_n(n/2))\ge5+5s$ gives $v_p(Q_n(n/2))\ge5+3s$. For the lower
  bound on the valuation of an infinite sum, since each term belongs to the
  closed ideal $p^{5+3s}\mathbb Z_p$, the limit lies in it as well.
- $h\in\mathbb Q_p\langle X\rangle$ suffices: $(X-n)^2h$ has value and
  derivative 0 at $X=n$, and the denominators of $h$ (such as $n!^2$ coming
  from $\binom Xn^2$) do not obstruct evaluation.

That is, the note's leaving general $n$ as an "open problem" appears to be
not because of a restriction in this estimate, but because the author of the
note missed that the restriction was only in the statement.

## 4. Reading of `proof.md` §3–4

- **Exact formula (3.1).** The cancellation of the $\mathcal B_n(n/2)$ terms
  and the cancellation of $a_n^3$ were confirmed by direct expansion. Even
  if $C_n$ is not a $p$-adic unit (e.g. $p=7,n=9$, where $v_7(C_9)=1$), the
  cancellation occurs at the level of a rational identity, so there is no
  problem. $a_n\ne0$ (since $n$ is odd, the factors $1-n/(2i)\ne0$), and
  $\rho(n/2)\in1+p^3\mathbb Z_p$, so it is a unit.
- **Estimate.** The valuation of $\delta=\rho(n/2)-1$ is at least $3+3s$,
  and in $(1+\delta)^{-3}-1=-3\delta+O(\delta^2)$ the binomial coefficient
  $\binom{-3}{k}=(-1)^k\binom{k+2}{2}$ is an integer, so the error
  valuation is $6+6s\ge5+5s$.
  The valuation of $n^2Q_n(n/2)/\rho$ is at least $5+5s$. Hence the
  left-hand side is $\varepsilon\lambda_p+O(p^{2+2s})$,
  $\lambda_p=-9\gamma/(4p^3)\in\mathbb Z_p$.
  That it is stronger than $\bmod p^2$ when $s\ge1$ is also correct
  (however, the identification of $\lambda_p$ below is up to $\bmod p^2$,
  so the final congruence is $\bmod p^2$).
- **Identification of $\lambda_p$.** At $n=1$,
  $-6\gamma\equiv p^2H_2(p)\pmod{p^5}$, so
  $\lambda_p\equiv 3H_2(p)/(8p)\pmod{p^2}$. The harmonic-sum side:
  for $p>5$, $p-1\nmid4$, so $H_4\equiv0\pmod p$;
  by the expansion of $(p-i)^{-3}$,
  $2H_3\equiv-3pH_4\equiv0\pmod{p^2}$;
  by the expansion of $(p-i)^{-1}$,
  $2\mathcal H_{p-1}\equiv-pH_2\pmod{p^4}$
  (the $p^2H_3,p^3H_4$ terms have valuation $\ge4$). Hence
  $\lambda_p\equiv-\tfrac34\mathcal H_{p-1}/p^2\pmod{p^2}$. All correct.
- **The condition $p>5$ is essential.** For $p=5$, $\kappa$ drops to 4, and
  indeed for $n=3,5,7,15,25$ the valuation of the difference is 1, so the
  congruence $\bmod{25}$ is false (numerical check). This matches exactly
  the $p>5$ in the statement.
- **Lemma 7.1 (exact identity)** is also depended on, so it was checked: the
  certificate identity
  $t_j-K\binom{z-1}j^2=g(j+1)t_{j+1}-g(j)t_j$ is 0 by symbolic computation,
  and the sign in $a_n=\sigma_nC_n$ (using $(-1)^{n-1}=1$) is also correct.
  Identity (A) was confirmed by exact rational computation for odd $n\le61$.

## 5. Numerical Reproduction

- Rerunning the existing `verify.py`: 75 cases ($p\le31$, $pn\le400$), no
  counterexample, $\min v_p(\text{left-hand side}-\text{right-hand side})=2$,
  $\min\bigl(v_p(Q_n(n/2))-(5+3s)\bigr)=0$. Consistent with the numbers in
  `proof.md` §5.
- Extended check (exact rational computation):
  $p\in\{7,11,13,17,19,23,29,31,37,41,43\}$,
  $n\in\{1,3,9,15,21,27,33,35,39,45,49,55,63,77,91,99,121\}$, 80 cases with
  $pn\le650$. No counterexample, minimum valuation of the difference 2,
  minimum excess in the $Q$ estimate 0 (sharp).
  Cases with $p\mid n$ (e.g. $(7,63),(7,77),(7,91)$, where $v_p(C_n)=1$ and
  $s=1$) also pass.
- Intermediate-step numerics: the 180 double-root cases of Lemma 7.4 (§2),
  the Lemma 7.1 identity for $n\le61$ (§4),
  $n^2Q_n(n)=\rho(n)-1$ confirmed exactly in 36 cases with
  $p\in\{7,11,13\}$, $n\in\{1,2,3,4,5,6,7,9,10,14,15,21\}$ (including even),
  and the coefficient valuations of Lemma 7.2 (§1).

## 6. Remaining Points (All Minor)

1. In Lemma 7.2 of the source, the rearrangement and sign line for
   $W(-1-X)=W(X)$ is omitted.
2. In the division in Lemma 7.4 of the source, the reason the quotient is a
   Tate series is compressed (§2 fills it in). When writing it as a paper,
   it is better to state it explicitly via Weierstrass division.
3. The application of the formal $\exp/\log$ identities is compressed. It is
   standard, so there is no problem.
4. The probability of success of 85–90% in `proof.md` §6 is low by the
   post-reading standard.
   The "about 95% or more" assuming the lemmas is also conservative.

Conclusion: the proof for general odd $n$ is complete assuming the lemmas of
§7 of the note, and those lemmas themselves passed the independent reading.
The restriction $n=p^{r-1}$ in the midpoint estimate was only in the
statement, not in the proof.
