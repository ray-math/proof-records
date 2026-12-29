# Liu 6.1 B — Attempted Proofs of the t-Sum Identities T1·T2·T3

Date checked: 2026-12-29. The assumptions and notation are the same as in `numeric.md`.
$p\ge5$ prime, $m=\lfloor p/3\rfloor$, $\varepsilon=(p/3)$,
$\alpha_t=(3t-1)!/(3^{3t}(t!)^3)$ ($3t<p$),
$S_1=\sum_{3t<p}\alpha_t$, $S_1'=\sum\alpha_tH_t$,
$S_1H=\sum\alpha_tH_{3t-1}$,
$\beta=-\sum_{p<3t<2p}(3t-p-1)!/(3^{3t}(t!)^3)$,
$3^{p-1}=1+pq_3+p^2r_3\pmod{p^3}$.

## Conclusions First

- **T2 is proved** (§§2–3 below; the only citations are standard properties of
  Bernoulli polynomials). It proceeds directly, without passing through the sum
  $\sum_j\binom{2j}{j}/j^2$ of Liu Lemma 3.2.
- **T1 is proved up to mod $p$** (§4, citing Glaisher's congruence).
  The mod $p^2$ part has been reduced exactly to the single equation (\*),
  but is not yet proved.
- **T3 has been unified in the form
  $\sum_{t<p}\alpha_t(H_{3t-1}-H_t)\equiv q_3^2/2$**, but is not yet proved (§5).
- Probability of success: about **65–75%** that the remaining T1($p^2$)·T3 can
  be closed by a $\Gamma_p$/Dwork expansion or finite polylog
  (Mirimanoff identity), and about **35–45%** by pure harmonic congruences
  alone. The reasons are in §6.

## 1. Reduction to $m$: the $\delta=p/3$ Expansion

$\{1/3,2/3\}=\{-m+\delta,\ m+1-\delta\}$, $\delta=p/3$ (an exact rational
identity). Since $\alpha_t=c_t/(3t)$, $c_t=(1/3)_t(2/3)_t/(t!^2)$,

$$
\alpha_t=\frac{P_t(\delta)}{3t},\qquad
P_t(\delta)=\frac{(-m+\delta)_t(m+1-\delta)_t}{(t!)^2}.
$$

Setting $P_t:=P_t(0)=(-1)^t\binom mt\binom{m+t}{t}$ ($0$ if $t>m$),

- $t\le m$: $\alpha_t=\dfrac{P_t}{3t}\bigl[1+\delta(H_{m-t}-H_{m+t})+O(p^2)\bigr]$
  (logarithmic derivative: $\sum_{j<t}\bigl(\frac1{j-m}-\frac1{m+1+j}\bigr)=H_{m-t}-H_{m+t}$).
  Hence
  $$
  S_1\equiv A_m+\frac p3D_m\pmod{p^2},\quad
  A_m=\sum_{t=1}^m\frac{P_t}{3t},\quad
  D_m=\sum_{t=1}^m\frac{P_t(H_{m-t}-H_{m+t})}{3t},
  $$
  $$
  S_1'\equiv B_m:=\sum_{t=1}^m\frac{P_tH_t}{3t},\qquad
  S_1H\equiv C_m:=\sum_{t=1}^m\frac{P_tH_{3t-1}}{3t}\pmod p.
  $$
- $t>m$: $P_t(0)=0$ and
  $P_t'(0)=(-1)^m(t-m-1)!(m+t)!/(t!)^2$, so
  $\alpha_t/p\equiv P_t'(0)/(9t)\pmod p$.
  If $t>2m+1$, $(m+t)!$ contains a factor $p$, so this value is $0$ mod $p$,
  and in the band2 range it agrees with the definition of $\beta$. That is,
  $$
  \beta\equiv\sum_{t=m+1}^{p-1}\frac{P_t'(0)}{9t}\pmod p,\qquad
  \sum_{t<p}\alpha_t\equiv S_1+p\beta\pmod{p^2}.
  $$

Thus T1·T3 are equivalent to the following two equations.

$$
\frac{A_m-q_3}{p}+\frac{D_m}{3}+\beta\equiv r_3-\frac{q_3^2}{2}\pmod p
\tag{*}
$$
$$
C_m-B_m+\beta\equiv\frac{q_3^2}{2}\pmod p. \tag{**}
$$

## 2. The Exact Identities $A_m$, $B_m$ (Legendre Generating Function)

$\sum_tP_tz^t={}_2F_1(-m,m+1;1;z)=P_m^{\mathrm{Leg}}(1-2z)$ and
$\sum_mP_m^{\mathrm{Leg}}(x)t^m=(1-2xt+t^2)^{-1/2}$.

**$A_m=-\frac23H_m$.**
Since $A_m=\frac13\int_0^1\frac{P_m^{\mathrm{Leg}}(1-2z)-1}{z}dz$,

$$
\sum_mA_mt^m=\frac13\int_0^1
\frac{[(1-t)^2+4zt]^{-1/2}-(1-t)^{-1}}{z}dz.
$$

Substituting $s=\sqrt{(1-t)^2+4zt}$, the integrand becomes
$-2/[(1-t)(s+1-t)]$ ($s:1-t\to1+t$), and

$$
\sum_mA_mt^m=\frac{2\log(1-t)}{3(1-t)}=-\frac23\sum_mH_mt^m.
$$

**$B_m=-\frac23\bar H_m^{(2)}$**,
$\bar H_m^{(2)}=\sum_{j\le m}(-1)^{j-1}/j^2$.
Using $H_t=\int_0^1\frac{1-u^t}{1-u}du$ and
$G_m(z)=\sum_tP_tz^t/(3t)$, we have
$B_m=\int_0^1\frac{G_m(1)-G_m(u)}{1-u}du$, and interchanging the order of
integration,

$$
\sum_mB_mt^m=\frac13\int_0^1
\frac{[(1-t)^2+4wt]^{-1/2}-(1-t)^{-1}}{w}(-\log(1-w))dw.
$$

With the same substitution $s=\sqrt{(1-t)^2+4wt}$, followed by $y=s+1-t$,
we have $1-w=(2-y)(y+2t)/(4t)$, so

$$
\sum_mB_mt^m=\frac{2}{3(1-t)}\int_{2-2t}^{2}
\frac{\log(2-y)+\log(y+2t)-\log(4t)}{y}dy.
$$

An antiderivative is $-\mathrm{Li}_2(y/2)-\mathrm{Li}_2(-y/(2t))$ (the log
terms cancel), and the difference of the values at the two endpoints,
$F(t)=-\mathrm{Li}_2(1)-\mathrm{Li}_2(-1/t)+\mathrm{Li}_2(1-t)
+\mathrm{Li}_2(1-1/t)$, satisfies
$F'(t)=-\log(1+t)/t=\frac{d}{dt}\mathrm{Li}_2(-t)$ and
$F(1)=\mathrm{Li}_2(-1)$, so $F(t)=\mathrm{Li}_2(-t)$. Hence

$$
\sum_mB_mt^m=\frac{2\,\mathrm{Li}_2(-t)}{3(1-t)}
=-\frac23\sum_m\bar H_m^{(2)}t^m.
$$

## 3. Proof of T2 Complete

$\bar H_m^{(2)}=H_m^{(2)}-\frac12H_{\lfloor m/2\rfloor}^{(2)}$ and
$\lfloor m/2\rfloor=\lfloor p/6\rfloor$.
By Faulhaber we show the following ($n=p-2$, $r=3,6$, $k_r=\lfloor p/r\rfloor$,
$\delta_r=\{p/r\}$):

$$
\sum_{j\le k_r}\frac1{j^2}\equiv\sum_{j\le k_r}j^{p-3}
=\frac{B_n(k_r)-B_n}{n}+k_r^{p-3}\pmod p.
$$

$B_n=0$ ($n$ odd $>1$), $k_r\equiv-\delta_r\pmod p$, and since
$B_n(x)\in\mathbb Z_{(p)}[x]$,
$B_n(k_r)\equiv B_n(-\delta_r)
=B_n(1-\delta_r)-n\delta_r^{\,n-1}
=-B_n(\delta_r)-n\delta_r^{p-3}\pmod p$
($n-1=p-3$ even). This cancels with $k_r^{p-3}\equiv\delta_r^{p-3}$, giving

$$
\sum_{j\le\lfloor p/r\rfloor}\frac1{j^2}
\equiv-\frac{B_{p-2}(\delta_r)}{p-2}
\equiv\frac12B_{p-2}(\delta_r)\pmod p.
$$

- $r=3$: $\delta_3=1/3$ or $2/3$, and $B_n(2/3)=-B_n(1/3)$, so
  $H_m^{(2)}\equiv\frac12\varepsilon B_{p-2}(1/3)$.
- $r=6$: $\delta_6=1/6$ or $5/6$, so
  $H_{\lfloor p/6\rfloor}^{(2)}\equiv\frac12\varepsilon B_{p-2}(1/6)$.
  From the duplication formula $B_n(1/6)+B_n(2/3)=2^{1-n}B_n(1/3)$ and
  $2^{1-n}=2^{3-p}\equiv4\pmod p$, we get
  $B_{p-2}(1/6)\equiv5B_{p-2}(1/3)\pmod p$,
  i.e. $H_{\lfloor p/6\rfloor}^{(2)}\equiv\frac52\varepsilon B_{p-2}(1/3)$.

Therefore

$$
S_1'\equiv B_m=-\frac23\Bigl(H_m^{(2)}-\frac12H_{\lfloor p/6\rfloor}^{(2)}\Bigr)
\equiv-\frac23\Bigl(\frac12-\frac54\Bigr)\varepsilon B_{p-2}(1/3)
=\frac12\Bigl(\frac p3\Bigr)B_{p-2}\Bigl(\frac13\Bigr)\pmod p.
$$

This is T2. (It also agrees with the numerical check that it equals the sum
in Liu Lemma 3.2.)

## 4. T1: Mod $p$ Complete, Mod $p^2$ Reduced to Equation (\*)

$S_1\equiv A_m=-\frac23H_m\pmod p$, and using Glaisher's congruence
$H_{\lfloor p/3\rfloor}\equiv-\frac32q_3\pmod p$ gives
$S_1\equiv q_3\pmod p$.

All that remains is (\*). Here $r_3$ (the second-order Fermat quotient)
appears, so harmonic congruences mod $p$ alone do not suffice; one needs to
know the mod $p^2$ expansion of $H_m$ together with the mod $p$ value of
$D_m/3+\beta$.
The key observation is that $D_m/3+\beta$ agrees mod $p$ with
$\Phi'(0)/3$, where $\Phi(\delta)=\sum_{t<p}P_t(\delta)/(3t)$
(the terms with $t>m$ produce $\beta$).

## 5. The Unified Form of T3

In the terms with $t>m$, $H_{3t-1}$ contains a term $1/p$ and
$\alpha_t$ contains a factor $p$, so the product survives mod $p$
(in band2 it is exactly the term of $\beta$, in band3 it is $0$).
For $t\le m$ there is no such term. Hence (**) is equivalent to

$$
\sum_{t=1}^{p-1}\alpha_t\bigl(H_{3t-1}-H_t\bigr)\equiv\frac{q_3^2}{2}\pmod p
\tag{***}
$$

(the left-hand side is read as a $p$-adic number).
Since $H_{3t-1}-H_t=\int_0^1\frac{u^t-u^{3t-1}}{1-u}du$, writing
$\Phi_p(z)=\sum_{t<p}\alpha_tz^t$, (***) is the value of
$\int_0^1\frac{\Phi_p(u)-u^{-1}\Phi_p(u^3)}{1-u}du$.
The form $q_3^2/2$ suggests a Mirimanoff-type identity arising from the
square of the finite polylog
$\pounds_1(\omega)=\sum_{j<p}\omega^j/j$ ($\omega^3=1$, $\omega\ne1$).

## 6. Remaining Routes and Probability of Success

1. **The $\Gamma_p$/Dwork route (promising, 65–75%)**:
   $\Phi_p(1)=S_1+p\beta$ and its $\delta$-derivative are the coefficient of
   the logarithmic singularity and the constant term at $z=1$ of the
   truncation of ${}_2F_1(1/3,2/3;1;z)$.
   Inserting the values $\psi_p(1/3),\psi_p'(1/3)$ via a Gross–Koblitz-type
   $\Gamma_p$ expansion should yield the $r_3$ term of (\*) and the
   $q_3^2/2$ of (***) simultaneously.
   The key lemma to check: the mod $p^2$ expansion of the truncated
   hypergeometric integral (applying Dwork's lemma from the literature in
   the case $a=1/3$, $a_1=\pm1/3$).
2. **The finite polylog route**: convert (***) into coefficient extraction
   from $\pounds_1(\omega)^2$ and cite a Mirimanoff identity
   (Mattarei–Tauraso, etc.). This fits T3, but the $r_3$ in T1 requires a
   mod $p^2$ finite polylog, which is heavier.
3. **The pure harmonic route (35–45%)**: we checked by linear algebra mod
   primes ($m\le90$, basis of 81 elements) that $C_m,D_m$ cannot be
   expressed as linear combinations of $H_m,H_{2m},H_{3m}$, alternating sums,
   $\chi_3$ sums, and their products.
   That is, there are no exact identities for $C_m,D_m$ like those for
   $A_m,B_m$, and the cancellation with the boundary term $\beta$ must be
   handled directly mod $p$.

In short, the current state is **T2 complete, T1 mod $p$ complete, and
T1 mod $p^2$ and T3 unproved but reduced exactly to equations (\*)·(***)**.
The next step is to locate the key lemma of item 1 above precisely in the
literature and substitute the case $a=1/3$.
