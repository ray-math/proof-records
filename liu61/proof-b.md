# Liu Conjecture 6.1, B branch — 종이 증명 시도

결론 먼저: 전체를 명시적인 절단합 항등식 3개로 축소했고, 그 3개는 아직 증명 못 했다.
나머지 단계(밴드 분해, 전개, collapse)는 닫혔다. 항등식은 $p\le 43$에서 수치 확인했다.

## 목표

$p\ge5$ 소수, $n\ge1$,
$$u_n=\sum_k(-1)^k3^{\,n-3k}\binom{n}{3k}\binom{3k}{2k}\binom{2k}{k},\qquad
u_{np}\equiv u_n+\tfrac32p^2n^2u_{n-1}\Bigl(\frac p3\Bigr)B_{p-2}\Bigl(\tfrac13\Bigr)\pmod{p^3}.$$
Liu Lemma 3.2의 $S:=\sum_{j=1}^{p-1}\binom{2j}{j}/j^2\equiv\frac12(\frac p3)B_{p-2}(1/3)\pmod p$를 쓰면
목표는 $u_{np}-u_n\equiv 3p^2n^2u_{n-1}S\pmod{p^3}$와 같다.
C 경우(Theorem 2.2)와 달리 B는 off-diagonal 항에 $p$가 하나만 나와 상쇄가 필요하다.

## $k$별 축소 (핵심 구조)

$T(N,K)=(-1)^K3^{N-3K}N!/((N-3K)!(K!)^3)$로 두면 $u_N=\sum_KT(N,K)$이다.
$K=kp+t\ (0\le t<p)$, $a=n-3k\ge0$로 나눈다. 주장:
$$\sum_{t=0}^{p-1}T(np,kp+t)\equiv T(n,k)+p^2\,an\,T(n,k)S\pmod{p^3}\tag{*}$$
이게 되면 합산은 쉽다: $aT(n,k)=3nT(n-1,k)$ ($a=0$이면 양쪽 0)이므로
$\sum_k anT(n,k)=3n^2u_{n-1}$이고 목표가 나온다.

$R_t=T(np,kp+t)/T(n,k)\in\mathbb Z_{(p)}$로 두면
$v_p(R_t)=a+v_p(a!)-v_p((ap-3t)!)$에서 밴드가 갈린다.

- $t=0$: $v_p=0$ (대각항)
- $0<3t<p$: $v_p=1+v_p(a)$ (band I)
- $p<3t<2p$: $v_p=2+v_p(a)+v_p(a-1)$ (band II, $a\ge2$일 때만 항 존재)
- $3t>2p$: $v_p\ge3$, mod $p^3$에서 버린다.

## 전개 (증명 완료 부분)

대각항: 이항비율 곱으로 쓰면 Jacobsthal–Kazandzidis
($\binom{mp}{m'p}/\binom{m}{m'}\equiv1\pmod{p^{3+v_p(mm'(m-m'))}}$, Gorodetsky Lemma 4.1)에 의해
$R_0\equiv3^{(p-1)a}\pmod{p^3}$.

band I: $U(m)=m!$에서 $p$ 인자를 뺀 것으로 두고
$G(m,r)=U(mp+r)/(U(m)r!)$ ($0\le r<p$)라 하면, 블록 곱 전개와
Wolstenholme $H_{p-1}\equiv0\pmod{p^2}$로
$G(m,r)\equiv(-1)^m[1+p(-mw+mH_r)]\pmod{p^2}$ ($w$는 Wilson quotient).
이를 $R_t$의 단위 부분에 넣고 $(p-3t)!$ 전개와 합치면 $w$가 상쇄되어,
$p\nmid a$일 때 $c_t:=(3t)!/(t!^3 27^t)$에 대해
$$R_t\equiv-\frac{pa\,c_t}{3t}\Bigl[1+p\bigl(aq_1-aH_{3t-1}-3kH_t\bigr)\Bigr]\pmod{p^3},$$
여기서 $Q=(3^{p-1}-1)/p$, $q_1\equiv Q\pmod p$.
일반적으로 $R_t/p^{1+v_p(a)}\equiv-(a/p^{v_p(a)})c_t/(3t)\pmod p$.

band II: 단위 부분만 mod $p$로 계산하면 ($p\nmid a(a-1)$인 경우, 아니면 기여 0)
$$R_t\equiv-p^2a(a-1)\frac{3^{-3t}(3t-p-1)!}{(t!)^3}\pmod{p^3}.$$

경우 나누기: $a=0$이면 대각항만 남아 Jacobsthal로 끝.
$v_p(a)\ge2$이면 전부 $1\bmod p^3$로 끝나고 우변 $anS\equiv0$.
$v_p(a)=1$이면 대각항 $p^2$ 계수 $a'q_1$ ($a=pa'$)와 band I 합
$-a'\sum_{3t<p}c_t/(3t)$가 상쇄되어야 하며, 이는 아래 (A)의 mod $p$ 부분과 같다.

$p\nmid a$인 본 경우, $m=\lfloor p/3\rfloor$,
$L=\sum_{t=1}^{m}c_t/(3t)$, $\ell=(L-Q)/p\bmod p$,
$H_2=\sum_{p/3<t<2p/3}-3^{-3t}(3t-p-1)!/(t!)^3\bmod p$로 두면
위 전개들을 합쳐 $(*)$의 $p^2$ 계수 $E$는
$$\frac{E}{a}=\Bigl[-\ell-\frac{q_1^2}{2}-H_2\Bigr]
+a\Bigl[\sum_{t=1}^{m}\frac{c_tH_{3t-1}}{3t}+H_2-\frac{q_1^2}{2}\Bigr]
+3k\sum_{t=1}^{m}\frac{c_tH_t}{3t}\pmod p$$
가 된다. (대각항의 $q_2$ 항은 $L$의 전개와 상쇄된다.)

## 막힌 지점: 절단합 항등식 3개

다음이 성립하면 $(*)$가 완성된다. 아직 증명 못 했다.

- (A) $L\equiv Q\pmod p$, 더 정확히 $\ell+H_2+q_1^2/2\equiv0\pmod p$
  (즉 $L\equiv Q-p(H_2+q_1^2/2)\pmod{p^2}$)
- (B) $\displaystyle\sum_{t=1}^{m}\frac{c_tH_t}{3t}\equiv S\pmod p$
- (C) $\displaystyle\sum_{t=1}^{m}\frac{c_tH_{3t-1}}{3t}+H_2-\frac{q_1^2}{2}\equiv S\pmod p$

참고로 $t$를 $p-1$까지 늘리면 band II 기여가 $H_2$와 합쳐져
(A)는 $\sum_{t=1}^{p-1}c_t/(3t)\equiv Q-\frac p2q_1^2\pmod{p^2}$
($\approx p^{-1}\log_p3$), (C)는
$\sum_{t=1}^{p-1}c_tH_{3t-1}/(3t)-q_1^2/2\equiv S$ 꼴이 된다.
즉 셋 다 ${}_2F_1(1/3,2/3;1;\cdot)$ 절단합의 조화 가중 합동식이며,
Liu Lemma 3.2·3.3만으로는 바로 안 나온다. $p$-adic Gamma 전개나
Sun–Mao식 조화합 방법으로 접근할 자리다.

수치 확인 (2026-12-29, 직접 계산): (A)(B)(C) 모두 $p=5,7,\dots,43$에서 성립.
$(*)$ 자체도 $p\le23$, $n\le12$ 범위에서 성립 확인.

## 성공 가능성

항등식 자체가 참일 가능성은 수치상 매우 높다. 남은 일은 (A)(B)(C)의 증명뿐이라
B branch 완성 가능성은 약 65%로 본다. Cartier 연산자 관점에서는 같은 막힘이
$\mathrm{typ}(\Delta_1)\equiv3pS\pmod{p^2}$,
$\mathrm{typ}(\Delta_1^2)\equiv6S\Lambda\pmod p$
($\Lambda=3-x^2/y-y^2/x-1/(xy)$, $\Delta_1=(\Lambda^p-\Lambda(x^p,y^p))/p$)로 나타나며,
이쪽이 더 짧은 길이 될 수도 있다.
