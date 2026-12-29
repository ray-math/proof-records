# Liu 6.1 B — t-합 항등식 T1·T2·T3 증명 시도

확인일: 2026-12-29. 전제와 기호는 `numeric.md`와 같다.
$p\ge5$ 소수, $m=\lfloor p/3\rfloor$, $\varepsilon=(p/3)$,
$\alpha_t=(3t-1)!/(3^{3t}(t!)^3)$ ($3t<p$),
$S_1=\sum_{3t<p}\alpha_t$, $S_1'=\sum\alpha_tH_t$,
$S_1H=\sum\alpha_tH_{3t-1}$,
$\beta=-\sum_{p<3t<2p}(3t-p-1)!/(3^{3t}(t!)^3)$,
$3^{p-1}=1+pq_3+p^2r_3\pmod{p^3}$.

## 결론 먼저

- **T2는 증명 완료** (아래 §2–3, 인용은 Bernoulli 다항식의 표준 성질뿐).
  Liu Lemma 3.2의 합 $\sum_j\binom{2j}{j}/j^2$를 거치지 않고 직접 간다.
- **T1은 mod $p$까지 증명 완료** (§4, Glaisher 합동식 인용).
  mod $p^2$ 부분은 식 (\*) 하나로 정확히 축소됐으나 아직 미증명.
- **T3는 $\sum_{t<p}\alpha_t(H_{3t-1}-H_t)\equiv q_3^2/2$ 형태로 통일**됐으나 미증명 (§5).
- 성공 가능성: 남은 T1($p^2$)·T3를 $\Gamma_p$/Dwork 전개나 finite polylog
  (Mirimanoff 항등식)로 닫을 가능성 약 **65–75%**, 순수 harmonic 합동식만으로는
  약 **35–45%**. 이유는 §6.

## 1. $m$으로의 축소: $\delta=p/3$ 전개

$\{1/3,2/3\}=\{-m+\delta,\ m+1-\delta\}$, $\delta=p/3$ (정확한 유리수 등식).
$\alpha_t=c_t/(3t)$, $c_t=(1/3)_t(2/3)_t/(t!^2)$이므로

$$
\alpha_t=\frac{P_t(\delta)}{3t},\qquad
P_t(\delta)=\frac{(-m+\delta)_t(m+1-\delta)_t}{(t!)^2}.
$$

$P_t:=P_t(0)=(-1)^t\binom mt\binom{m+t}{t}$ ($t>m$이면 $0$)로 두면

- $t\le m$: $\alpha_t=\dfrac{P_t}{3t}\bigl[1+\delta(H_{m-t}-H_{m+t})+O(p^2)\bigr]$
  (로그미분: $\sum_{j<t}\bigl(\frac1{j-m}-\frac1{m+1+j}\bigr)=H_{m-t}-H_{m+t}$).
  따라서
  $$
  S_1\equiv A_m+\frac p3D_m\pmod{p^2},\quad
  A_m=\sum_{t=1}^m\frac{P_t}{3t},\quad
  D_m=\sum_{t=1}^m\frac{P_t(H_{m-t}-H_{m+t})}{3t},
  $$
  $$
  S_1'\equiv B_m:=\sum_{t=1}^m\frac{P_tH_t}{3t},\qquad
  S_1H\equiv C_m:=\sum_{t=1}^m\frac{P_tH_{3t-1}}{3t}\pmod p.
  $$
- $t>m$: $P_t(0)=0$이고
  $P_t'(0)=(-1)^m(t-m-1)!(m+t)!/(t!)^2$이므로
  $\alpha_t/p\equiv P_t'(0)/(9t)\pmod p$.
  $t>2m+1$이면 $(m+t)!$에 $p$ 인자가 있어 이 값은 mod $p$에서 $0$이고,
  band2 구간에서는 $\beta$의 정의와 일치한다. 즉
  $$
  \beta\equiv\sum_{t=m+1}^{p-1}\frac{P_t'(0)}{9t}\pmod p,\qquad
  \sum_{t<p}\alpha_t\equiv S_1+p\beta\pmod{p^2}.
  $$

그래서 T1·T3는 다음 두 식과 동등하다.

$$
\frac{A_m-q_3}{p}+\frac{D_m}{3}+\beta\equiv r_3-\frac{q_3^2}{2}\pmod p
\tag{*}
$$
$$
C_m-B_m+\beta\equiv\frac{q_3^2}{2}\pmod p. \tag{**}
$$

## 2. 정확한 항등식 $A_m$, $B_m$ (Legendre 생성함수)

$\sum_tP_tz^t={}_2F_1(-m,m+1;1;z)=P_m^{\mathrm{Leg}}(1-2z)$이고
$\sum_mP_m^{\mathrm{Leg}}(x)t^m=(1-2xt+t^2)^{-1/2}$이다.

**$A_m=-\frac23H_m$.**
$A_m=\frac13\int_0^1\frac{P_m^{\mathrm{Leg}}(1-2z)-1}{z}dz$이므로

$$
\sum_mA_mt^m=\frac13\int_0^1
\frac{[(1-t)^2+4zt]^{-1/2}-(1-t)^{-1}}{z}dz.
$$

$s=\sqrt{(1-t)^2+4zt}$로 치환하면 피적분함수는
$-2/[(1-t)(s+1-t)]$가 되고 ($s:1-t\to1+t$),

$$
\sum_mA_mt^m=\frac{2\log(1-t)}{3(1-t)}=-\frac23\sum_mH_mt^m.
$$

**$B_m=-\frac23\bar H_m^{(2)}$**,
$\bar H_m^{(2)}=\sum_{j\le m}(-1)^{j-1}/j^2$.
$H_t=\int_0^1\frac{1-u^t}{1-u}du$와
$G_m(z)=\sum_tP_tz^t/(3t)$를 쓰면
$B_m=\int_0^1\frac{G_m(1)-G_m(u)}{1-u}du$이고, 적분 순서를 바꾸면

$$
\sum_mB_mt^m=\frac13\int_0^1
\frac{[(1-t)^2+4wt]^{-1/2}-(1-t)^{-1}}{w}(-\log(1-w))dw.
$$

같은 치환 $s=\sqrt{(1-t)^2+4wt}$, 이어서 $y=s+1-t$를 하면
$1-w=(2-y)(y+2t)/(4t)$라서

$$
\sum_mB_mt^m=\frac{2}{3(1-t)}\int_{2-2t}^{2}
\frac{\log(2-y)+\log(y+2t)-\log(4t)}{y}dy.
$$

원시함수는 $-\mathrm{Li}_2(y/2)-\mathrm{Li}_2(-y/(2t))$ (log 항 상쇄)이고,
구간 양끝 값의 차
$F(t)=-\mathrm{Li}_2(1)-\mathrm{Li}_2(-1/t)+\mathrm{Li}_2(1-t)
+\mathrm{Li}_2(1-1/t)$는
$F'(t)=-\log(1+t)/t=\frac{d}{dt}\mathrm{Li}_2(-t)$,
$F(1)=\mathrm{Li}_2(-1)$이라 $F(t)=\mathrm{Li}_2(-t)$이다. 따라서

$$
\sum_mB_mt^m=\frac{2\,\mathrm{Li}_2(-t)}{3(1-t)}
=-\frac23\sum_m\bar H_m^{(2)}t^m.
$$

## 3. T2 증명 완료

$\bar H_m^{(2)}=H_m^{(2)}-\frac12H_{\lfloor m/2\rfloor}^{(2)}$이고
$\lfloor m/2\rfloor=\lfloor p/6\rfloor$이다.
Faulhaber로 다음을 보인다 ($n=p-2$, $r=3,6$, $k_r=\lfloor p/r\rfloor$,
$\delta_r=\{p/r\}$):

$$
\sum_{j\le k_r}\frac1{j^2}\equiv\sum_{j\le k_r}j^{p-3}
=\frac{B_n(k_r)-B_n}{n}+k_r^{p-3}\pmod p.
$$

$B_n=0$ ($n$ 홀수 $>1$), $k_r\equiv-\delta_r\pmod p$,
$B_n(x)\in\mathbb Z_{(p)}[x]$라
$B_n(k_r)\equiv B_n(-\delta_r)
=B_n(1-\delta_r)-n\delta_r^{\,n-1}
=-B_n(\delta_r)-n\delta_r^{p-3}\pmod p$
($n-1=p-3$ 짝수). $k_r^{p-3}\equiv\delta_r^{p-3}$와 상쇄되어

$$
\sum_{j\le\lfloor p/r\rfloor}\frac1{j^2}
\equiv-\frac{B_{p-2}(\delta_r)}{p-2}
\equiv\frac12B_{p-2}(\delta_r)\pmod p.
$$

- $r=3$: $\delta_3=1/3$ 또는 $2/3$, $B_n(2/3)=-B_n(1/3)$이라
  $H_m^{(2)}\equiv\frac12\varepsilon B_{p-2}(1/3)$.
- $r=6$: $\delta_6=1/6$ 또는 $5/6$이라
  $H_{\lfloor p/6\rfloor}^{(2)}\equiv\frac12\varepsilon B_{p-2}(1/6)$.
  배가공식 $B_n(1/6)+B_n(2/3)=2^{1-n}B_n(1/3)$에서
  $2^{1-n}=2^{3-p}\equiv4\pmod p$이므로
  $B_{p-2}(1/6)\equiv5B_{p-2}(1/3)\pmod p$,
  즉 $H_{\lfloor p/6\rfloor}^{(2)}\equiv\frac52\varepsilon B_{p-2}(1/3)$.

따라서

$$
S_1'\equiv B_m=-\frac23\Bigl(H_m^{(2)}-\frac12H_{\lfloor p/6\rfloor}^{(2)}\Bigr)
\equiv-\frac23\Bigl(\frac12-\frac54\Bigr)\varepsilon B_{p-2}(1/3)
=\frac12\Bigl(\frac p3\Bigr)B_{p-2}\Bigl(\frac13\Bigr)\pmod p.
$$

이것이 T2다. (Liu Lemma 3.2의 합과 같다는 수치 확인과도 일치한다.)

## 4. T1: mod $p$ 완료, mod $p^2$는 식 (\*)로 축소

$S_1\equiv A_m=-\frac23H_m\pmod p$이고 Glaisher 합동식
$H_{\lfloor p/3\rfloor}\equiv-\frac32q_3\pmod p$를 쓰면
$S_1\equiv q_3\pmod p$이다.

남은 것은 (\*)뿐이다. 여기서 $r_3$ (2차 Fermat quotient)가 등장하므로,
mod $p$ harmonic 합동식만으로는 부족하고 $H_m$의 mod $p^2$ 전개와
$D_m/3+\beta$의 mod $p$ 값을 함께 알아야 한다.
$D_m/3+\beta$는 $\Phi(\delta)=\sum_{t<p}P_t(\delta)/(3t)$의
$\Phi'(0)/3$과 mod $p$에서 같다는 점이 핵심 관찰이다
($t>m$ 항이 $\beta$를 만든다).

## 5. T3의 통일 형태

$t>m$인 항에서는 $H_{3t-1}$에 $1/p$ 항이 들어 있고
$\alpha_t$에 $p$ 인자가 있어 곱이 mod $p$에서 살아남는다
(band2에서는 정확히 $\beta$의 항, band3에서는 $0$).
$t\le m$에서는 그런 항이 없다. 따라서 (**)는

$$
\sum_{t=1}^{p-1}\alpha_t\bigl(H_{3t-1}-H_t\bigr)\equiv\frac{q_3^2}{2}\pmod p
\tag{***}
$$

와 동등하다 (왼쪽은 $p$-진수로서 읽는다).
$H_{3t-1}-H_t=\int_0^1\frac{u^t-u^{3t-1}}{1-u}du$라
$\Phi_p(z)=\sum_{t<p}\alpha_tz^t$로 쓰면 (***)는
$\int_0^1\frac{\Phi_p(u)-u^{-1}\Phi_p(u^3)}{1-u}du$의 값이다.
$q_3^2/2$라는 형태는 finite polylog
$\pounds_1(\omega)=\sum_{j<p}\omega^j/j$ ($\omega^3=1$, $\omega\ne1$)의
제곱에서 나오는 Mirimanoff형 항등식을 시사한다.

## 6. 남은 길과 성공 가능성

1. **$\Gamma_p$/Dwork 경로 (유망, 65–75%)**:
   $\Phi_p(1)=S_1+p\beta$와 그 $\delta$ 미분은
   ${}_2F_1(1/3,2/3;1;z)$ 절단의 $z=1$에서의 로그 특이성 계수와 상수항이다.
   Gross–Koblitz형 $\Gamma_p$ 전개로
   $\psi_p(1/3),\psi_p'(1/3)$ 값을 넣으면 (\*)의 $r_3$ 항과
   (***)의 $q_3^2/2$가 동시에 나와야 한다.
   확인할 핵심 lemma: 절단 초등기하 적분의 mod $p^2$ 전개
   (문헌의 Dwork lemma를 $a=1/3$, $a_1=\pm1/3$인 경우에 적용).
2. **finite polylog 경로**: (***)를 $\pounds_1(\omega)^2$의
   계수 추출로 바꾸고 Mirimanoff 항등식
   (Mattarei–Tauraso 등)을 인용하는 길. T3에는 맞지만
   T1의 $r_3$는 mod $p^2$ finite polylog가 필요해 더 무겁다.
3. **순수 harmonic 경로 (35–45%)**: $C_m,D_m$은 $H_m,H_{2m},H_{3m}$,
   교대합, $\chi_3$ 합과 그 곱들의 선형결합으로 표현되지 않음을
   mod 소수 선형대수로 확인했다 ($m\le90$, 기저 81개).
   즉 $A_m,B_m$ 같은 정확한 항등식은 $C_m,D_m$에 없고,
   경계항 $\beta$와의 상쇄를 mod $p$에서 직접 다뤄야 한다.

즉 현재 상태는 **T2 완료, T1 mod $p$ 완료, T1 mod $p^2$와 T3는
식 (\*)·(***)로 정확히 축소된 미증명**이다.
다음 단계는 위 1번의 핵심 lemma를 문헌에서 정확히 찾아
$a=1/3$ 경우에 대입하는 것이다.
