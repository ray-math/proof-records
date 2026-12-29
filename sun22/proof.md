# Sun Conjecture 22 — Proof for General Odd $n$

## Conclusion

For a prime $p>5$, odd $n\ge1$, $\varepsilon=(-1)^{(p-1)/2}$, and
$\mathcal H_{p-1}=\sum_{i=1}^{p-1}1/i$,

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
\equiv -\frac34\,\varepsilon\,\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}
$$

holds. Here
$F(n)=\sum_{k=0}^{(n-1)/2}(42k+5)\binom{2k}{k}^3/4096^k$ and
$C_n=\binom{n-1}{(n-1)/2}16^{-(n-1)/2}$.

Key observation: the second exact identity and the double-root factorization
in §7 of the December 2026 note (iis:2612.01590,
https://isitsolved.com/journal/2612.01590/a-proof-of-swishers-k-3-supercongruence)
are already stated for arbitrary $L$ and arbitrary odd $n$, and the
restriction $n=p^{r-1}$ is imposed only on the midpoint estimate
(Lemma 7.5) and Theorem 3 that follow. But the proof of that estimate does
not use at all the fact that $n$ is a power of $p$. Rewriting it below,
unified by the single quantity $s=v_p(n)$, closes the case $p\nmid n$
($s=0$) and the case $n=p^sm$ at once.
The $T_n$ identity route is not needed.

Below, $O(p^a n^b)$ denotes a quantity whose $p$-adic valuation is at least
$a+bs$ ($s=v_p(n)$). All congruences are read in $\mathbb Z_p$.

## 1. Facts Taken from §7 of the Note

For odd $n$, set $\sigma_n=(-1)^{(n-1)/2}$,
$a_n=\prod_{1\le i<n}\bigl(1-\frac{n}{2i}\bigr)=\sigma_nC_n$,
$\binom{n/2}{n}=a_n/2$, and
$\mathcal B_L(X)=\sum_{0\le j<L}\binom{X}{j}^2$.

**(A) Exact identity** (note Lemma 7.1, (7.2)):

$$
F(n)=\sigma_n\,n\,a_n\bigl[4\mathcal B_n(n/2)+a_n^2\bigr].
$$

**(B) Interpolation series** (note Lemmas 7.2–7.3). For $p\ge7$,
$\mathcal L\in p^3\mathbb Z_p\langle X\rangle$ is an odd function, and there
exist $\gamma\in p^3\mathbb Z_p$ and $g_1,g_2\in\mathbb Z_p\langle X\rangle$
such that

$$
\mathcal L'(X)=u_1+3\gamma X^2+p^5X^4g_1(X),\qquad
\rho(X):=e^{\mathcal L(2X)-2\mathcal L(X)}=1+6\gamma X^3+p^5X^5g_2(X),
$$

$$
\mathcal L'(X+1)-\mathcal L'(X)=p\sum_{i=1}^{p-1}\frac1{i+pX}.
$$

Also, for $E_n(X)=\prod_{1\le v<pn,\,p\nmid v}\bigl(1-\frac{pX}{v}\bigr)$,
$E_n(X)=\exp(\mathcal L(n-X)+\mathcal L(X)-\mathcal L(n))$, so
$E_n(n)=1$, $E_n'(n)=\mathcal L'(n)-\mathcal L'(0)$, and

$$
\frac{a_{pn}}{a_n}=E_n(n/2)=\frac1{\rho(n/2)}.
$$

**(C) Double-root factorization** (note Lemma 7.4, arbitrary $L\ge1$):
setting $\Delta_L(X)=\mathcal B_{pL}(pX)-\rho(X)\mathcal B_L(X)$, there
exists $Q_L\in\mathbb Z_p\langle X\rangle$ such that

$$
\Delta_L(X)=L^2\binom{X}{L}^2Q_L(X),
$$

and all coefficients of $Q_L$ of degree $\ge3$ belong to $p^5\mathbb Z_p$.
We also use the factorization from the proof,
$\binom{pX}{pj+t}=\binom{X}{j}E_j(X)G_{j,t}(X)$,
$G_{j,t}(X)=\prod_{u=1}^{t}\frac{p(X-j)-u+1}{pj+u}$ ($G_{j,0}=1$).

## 2. Midpoint Estimate: $v_p(Q_n(n/2))\ge5+3s$ (the New Part)

Lemma 7.5 of the note is stated for $n=p^{r-1}$, but the proof below works
verbatim for an arbitrary positive integer $n$.

**Value at $X=0$.** The $X^2$ coefficient of $\Delta_n$ is $Q_n(0)$
($\binom{X}{n}^2=X^2/n^2+O(X^3)$). Meanwhile, the $X^2$ coefficient of
$\mathcal B_{pn}(pX)$ is $p^2\sum_{1\le i<pn}i^{-2}$ and that of
$\rho\mathcal B_n$ is $\sum_{1\le j<n}j^{-2}$, so
($\rho=1+O(X^3)$, $\mathcal B_n=1+O(X^2)$) the terms with $i=pj$ cancel and

$$
Q_n(0)=p^2H_2(pn),\qquad
H_2(pn):=\sum_{\substack{1\le i<pn\\ p\nmid i}}\frac1{i^2}.
$$

Differentiating the difference formula in (B) and summing over
$X=0,\dots,n-1$, since $\mathcal L''(0)=0$ ($\mathcal L$ is odd),
$\mathcal L''(n)=-p^2H_2(pn)$, i.e. $Q_n(0)=-\mathcal L''(n)$.
Differentiating (B) gives $\mathcal L''(n)=6\gamma n+O(p^5n^3)$, so

$$
n^2Q_n(0)=-6\gamma n^3+O(p^5n^5). \tag{2.1}
$$

**Value and derivative at $X=n$.** Applying (C) with $L=n+1$, since
$\binom{X}{n+1}$ has the factor $(X-n)$, $\Delta_{n+1}$ has a double root
at $X=n$. Also

$$
\Delta_{n+1}(X)-\Delta_n(X)
=\sum_{t=0}^{p-1}\binom{pX}{pn+t}^2-\rho(X)\binom{X}{n}^2.
$$

In the factorization of (C), if $t\ge1$ then $G_{n,t}$ contains the factor
$p(X-n)$, so

$$
\Delta_{n+1}(X)-\Delta_n(X)
=\binom{X}{n}^2\bigl[E_n(X)^2-\rho(X)\bigr]+(X-n)^2h(X)
$$

($h\in\mathbb Q_p\langle X\rangle$).
Setting $c(X)=\binom{X}{n}^2$, we have $c(n)=1$,
$\Delta_n(n)=n^2Q_n(n)$, and comparing the values and derivatives at $X=n$,
the $c'(n)$ terms cancel, giving

$$
n^2Q_n(n)=\rho(n)-1,\qquad
n^2Q_n'(n)=\rho'(n)-2\bigl(\mathcal L'(n)-\mathcal L'(0)\bigr).
$$

Inserting the expansions from (B), $\rho(n)-1=6\gamma n^3+O(p^5n^5)$,
$\rho'(n)=18\gamma n^2+O(p^5n^4)$, and
$\mathcal L'(n)-\mathcal L'(0)=3\gamma n^2+O(p^5n^4)$,

$$
n^2Q_n(n)=6\gamma n^3+O(p^5n^5),\qquad
n^3Q_n'(n)=12\gamma n^3+O(p^5n^5). \tag{2.2}
$$

**Midpoint.** A polynomial $q$ of degree $\le2$ satisfies
$4q(n/2)=q(0)+3q(n)-nq'(n)$. The coefficients of $Q_n$ of degree $\ge3$
belong to $p^5\mathbb Z_p$, and for a monomial $X^k$ ($k\ge3$) the
difference of the two sides is
$\bigl(2^{2-k}-3+k\bigr)n^k$, whose valuation is at least $ks\ge3s$
(the denominator is a power of 2, hence a $p$-adic unit), so

$$
4Q_n(n/2)=Q_n(0)+3Q_n(n)-nQ_n'(n)+O(p^5n^3).
$$

Multiplying both sides by $n^2$ and inserting (2.1), (2.2), since
$(-6+18-12)\gamma n^3=0$,

$$
4n^2Q_n(n/2)=O(p^5n^5),\qquad\text{i.e.}\qquad
v_p\bigl(Q_n(n/2)\bigr)\ge5+3s. \tag{2.3}
$$

If $p\nmid n$ then $Q_n(n/2)\in p^5\mathbb Z_p$, and if $p\mid n$ it is
that much stronger. Even if $C_n$ is not a $p$-adic unit (e.g. $p=7$,
$n=9$, where $v_7(C_9)=1$), $a_n^3$ cancels exactly in the algebra below,
so there is no problem.

## 3. Exact Formula for the Difference and the Estimate

Since $n$ is odd, $\sigma_{pn}=\varepsilon\sigma_n$.
Applying (C) with $L=n$, $X=n/2$ gives
$\mathcal B_{pn}(pn/2)=\rho(n/2)\mathcal B_n(n/2)+\frac14n^2a_n^2Q_n(n/2)$,
and applying (A) to $pn$ and $n$ with $a_{pn}=a_n/\rho(n/2)$ and
subtracting, the $\mathcal B_n(n/2)$ terms cancel, giving

$$
F(pn)-\varepsilon pF(n)
=\varepsilon\sigma_n pn\Bigl[a_{pn}^3-a_n^3
+a_{pn}a_n^2n^2Q_n(n/2)\Bigr].
$$

Since $C_n=\sigma_na_n$, dividing by $(pn)^4C_n^3$ ($x=n/2$),

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
=\frac{\varepsilon}{p^3n^3}
\left[\rho(x)^{-3}-1+\frac{n^2Q_n(x)}{\rho(x)}\right]. \tag{3.1}
$$

Now $\delta=\rho(x)-1=6\gamma x^3+O(p^5n^5)$ has valuation at least
$3+3s$, and $(1+\delta)^{-3}-1=-3\delta+O(\delta^2)$ (the binomial
coefficients are integers), so

$$
\rho(x)^{-3}-1=-18\gamma\Bigl(\frac n2\Bigr)^3+O(p^5n^5)
=-\frac94\gamma n^3+O(p^5n^5),
$$

where we used that $O(\delta^2)$ has valuation $6+6s\ge5+5s$.
Also, by (2.3), $n^2Q_n(x)/\rho(x)$ has valuation at least $5+5s$.
Hence the bracket in (3.1) is $-\frac94\gamma n^3+O(p^5n^5)$, and

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
=\varepsilon\lambda_p+O(p^{2+2s}),\qquad
\lambda_p:=-\frac{9\gamma}{4p^3}\in\mathbb Z_p. \tag{3.2}
$$

In particular, the left-hand side is a $p$-adic integer.

## 4. Identification of $\lambda_p$

In the case $n=1$, §2 gives $Q_1(0)=p^2H_2(p)$ and
$Q_1(0)=-\mathcal L''(1)=-6\gamma+O(p^5)$, so
$-6\gamma\equiv p^2H_2(p)\pmod{p^5}$, i.e.

$$
\lambda_p=\frac38\cdot\frac{-6\gamma}{p^3}
\equiv\frac{3H_2(p)}{8p}\pmod{p^2},
\qquad H_j:=\sum_{i=1}^{p-1}\frac1{i^j}.
$$

The harmonic-sum side is elementary. For $p>5$, $H_4\equiv0\pmod p$
($\sum_{i\in\mathbb F_p^\times}i^{-4}=0$, $p-1\nmid4$), and from the
substitution $i\mapsto p-i$ and the expansion
$(p-i)^{-3}\equiv-i^{-3}-3pi^{-4}\pmod{p^2}$,
$2H_3\equiv-3pH_4\equiv0\pmod{p^2}$, i.e. $H_3\in p^2\mathbb Z_p$.
Summing again $(p-i)^{-1}\equiv-i^{-1}-pi^{-2}-p^2i^{-3}-p^3i^{-4}\pmod{p^4}$,

$$
2\mathcal H_{p-1}\equiv-pH_2\pmod{p^4}
$$

(since $H_2\in p\mathbb Z_p$, $\mathcal H_{p-1}\in p^2\mathbb Z_p$).
Hence $\frac{H_2}{p}\equiv-\frac{2\mathcal H_{p-1}}{p^2}\pmod{p^2}$ and

$$
\lambda_p\equiv-\frac34\,\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}.
$$

Combined with (3.2), this gives the desired congruence. $\square$

## 5. Numerical Verification

`verify.py` (same folder) checks by exact rational computation:
$p\in\{7,11,13,17,19,23,29,31\}$,
$n\in\{1,3,5,7,9,11,13,15,21,25,27,35,49\}$, 75 cases with $pn\le400$.

- $\min v_p(\text{left-hand side}-\text{right-hand side})=2$ — the
  congruence holds exactly $\bmod p^2$ and is in general no stronger.
- $\min\bigl(v_p(Q_n(n/2))-(5+3s)\bigr)=0$ — the estimate (2.3) is sharp.
- Cases with $p\mid n$ (e.g. $(7,49)$, where $v_7(Q)=11=5+3\cdot2$) and
  cases where $C_n$ is not a $p$-adic unit (e.g. $(7,9)$, $v_7(C_9)=1$)
  all pass.

## 6. Dependencies and Remaining Checks

- The new part is only the generalization in §2 and the normalization in §3,
  and there are no sticking points.
  The piece with $p\nmid n$ and the piece with $n=p^sm$ are unified by the
  single quantity $s=v_p(n)$.
- What is depended on is only Lemmas 7.1–7.4 of §7 of the note. Since that
  note is stated to have been written with AI assistance and not to have
  undergone human review, complete confidence still requires an independent
  reading of Lemma 7.2 (the $\kappa=5$ expansion) and Lemma 7.4 (the
  double-root factorization). Both lemmas are stated for arbitrary $L$ and
  odd $n$, so the generalization needs no additional assumptions.
- Probability of success: assuming the lemmas of the note, the proof is
  complete (about 95% or more).
  Including the possibility of error in the lemmas themselves, it is put at
  about 85–90%.
