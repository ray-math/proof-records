# A361883/A361886 Bala 합동식의 $m\ge 4$ 경우

## 정리

$K\ge 1$인 정수(특히 $K=1,2$), $\varepsilon=\pm1$, $m\ge4$, 소수 $p\ge5$,
$n,r\ge1$에 대해
$$
F(N)=\frac1N\sum_{k=0}^{KN}\varepsilon^k (N+2k)\binom{N+k-1}{k}^{m}
$$
로 두면
$$
v_p\bigl(F(np^r)-F(np^{r-1})\bigr)\ge 3r,
\qquad\text{즉}\qquad
F(np^r)\equiv F(np^{r-1})\pmod{p^{3r}}
$$
이다(합동식은 $p$-진 valuation으로 해석).

핵심은 두 가지다. $p\nmid k$인 항은 $m\ge4$라서 항별로 이미
$p^{3r}$로 나눠지고, $p\mid k$인 항은 아래 단계 항과 항별로
Jacobsthal 합동식으로 비교된다. 가중치 $(N+2k)/N$이 두 단계에서
정확히 같아지는 것이 요령이다.

## 보조정리 1 (Jacobsthal, 비율형)

$p\ge5$, $a>b>0$이면
$$
v_p\!\left(\frac{\binom{pa}{pb}}{\binom{a}{b}}-1\right)
\ge 3+v_p\bigl(ab(a-b)\bigr).
$$
이는 Ljunggren의 $\binom{pa}{pb}\equiv\binom{a}{b}\pmod{p^3}$를
Jacobsthal이 강화한 고전적 결과다([1], 식 (4) 부근의 역사 정리 참조).
단순한 $\bmod p^3$ 형태로는 부족하고 $v_p(ab(a-b))$만큼의 추가
이득이 아래에서 실제로 쓰인다.

## 보조정리 2 (항의 valuation)

$k\ge1$이면
$$
\binom{N+k-1}{k}=\frac{N}{k}\binom{N+k-1}{k-1}
$$
이므로 $v_p\binom{N+k-1}{k}\ge v_p(N)-v_p(k)$이다.

## 증명

$N=np^r$, $A=np^{r-1}$로 두자($N=pA$). $F(N)$의 합을 $p\nmid k$와
$p\mid k$로 나눈다.

### 1. $p\nmid k$인 항

$k\ge1$, $p\nmid k$인 항은 $\varepsilon^k\frac{N+2k}{N}\binom{N+k-1}{k}^m$이다.
$s_0=v_p(N)\ge r$라 두면 $N+2k$는 $p$-진 단위($v_p(N)\ge1$, $p\nmid2k$)이고,
보조정리 2로 $v_p\binom{N+k-1}{k}\ge s_0$이다. 따라서 이 항의 valuation은
$$
-s_0+ms_0=(m-1)s_0\ge 3r
$$
이상이다($m\ge4$ 사용). 즉 이런 항은 전부 $\bmod p^{3r}$에서 사라진다.
($m=3$이면 $(m-1)s_0=2s_0$까지밖에 안 돼 항별 소멸이 안 되고,
역제곱합 소멸 같은 추가 상쇄가 필요하다.)

### 2. $p\mid k$인 항: 아래 단계와 항별 비교

$k=pt$로 쓰면 $0\le t\le KA$이고, $p$가 홀수라
$\varepsilon^{pt}=\varepsilon^t$이다. $t=0$ 항은 양쪽 모두 $1$이다.
$t\ge1$이면 가중치가
$$
\frac{N+2k}{N}=\frac{pA+2pt}{pA}=\frac{A+2t}{A}
$$
로 $F(A)$의 $t$번째 항 가중치와 정확히 같으므로, 보일 것은
$$
v_p\!\left(\frac{A+2t}{A}\bigl(X^m-Y^m\bigr)\right)\ge 3r,
\qquad
X=\binom{pA+pt-1}{pt},\quad Y=\binom{A+t-1}{t}
$$
이다. $M=A+t$, $s=v_p(A)\ge r-1$, $v=v_p(t)$로 두자.

먼저 $X-Y$를 추정한다. 항등식
$$
X=\frac{A}{M}\binom{pM}{pt},\qquad Y=\frac{A}{M}\binom{M}{t}
$$
(예: $\binom{pM-1}{pt}=\frac{pM-pt}{pM}\binom{pM}{pt}=\frac{A}{M}\binom{pM}{pt}$)와
보조정리 1($a=M$, $b=t$, $a-b=A$)에서
$$
v_p\!\left(\binom{pM}{pt}-\binom{M}{t}\right)
\ge v_p\!\binom{M}{t}+3+v_p(M)+v+s.
$$
$\binom{M}{t}=\frac{M}{A}Y$이므로 $v_p\binom{M}{t}=v_p(M)-s+v_p(Y)$이고,
$v_p(A/M)=s-v_p(M)$를 더하면
$$
v_p(X-Y)\ge 3+s+v+v_p(M)+v_p(Y). \tag{$\star$}
$$

다음으로 나머지 인자들을 추정한다. 보조정리 2의 변형
$X=\frac{A}{t}\binom{pM-1}{pt-1}$, $Y=\frac{A}{t}\binom{M-1}{t-1}$에서
$v_p(X),v_p(Y)\ge\max(0,s-v)$이고, 따라서
$$
v_p\!\left(\frac{X^m-Y^m}{X-Y}\right)
=v_p\!\left(\sum_{i=0}^{m-1}X^{m-1-i}Y^i\right)
\ge (m-1)\max(0,s-v)
$$
($X=Y$이면 왼쪽 차 자체가 $0$). 또
$v_p\bigl(\frac{A+2t}{A}\bigr)\ge\min(0,v-s)$이며, $v<s$이면 등호다.

**경우 $v<s$.** 이때 $v_p(M)=v$, $v_p(Y)\ge s-v$이므로
($\star$)에서 $v_p(X-Y)\ge 3+2s+v$이고, 전체 valuation은
$$
(v-s)+(3+2s+v)+(m-1)(s-v)=3+ms+(3-m)v
$$
이상이다. $m\ge4$라 $v$의 계수가 음수이고 $v\le s-1$이므로
$$
\ge 3+ms+(3-m)(s-1)=3s+m\ge 3(r-1)+4=3r+1.
$$

**경우 $v\ge s$.** 이때 $v_p(M)\ge s$, $v_p(Y)\ge0$,
$v_p\bigl(\frac{A+2t}{A}\bigr)\ge0$, 코인자 valuation $\ge0$이므로
($\star$)에서 전체 valuation은
$$
3+s+v+v_p(M)\ge 3+3s\ge 3r
$$
이상이다.

이로써 $p\mid k$인 항은 $F(A)$의 대응 항과 $\bmod p^{3r}$에서 같고,
$p\nmid k$인 항은 사라지므로 정리가 증명된다. $\square$

## 비고

- **Coster 정리로 직접 귀착되지는 않는다.** Coster의 일반형은
  $u(N,\alpha,\beta,\varepsilon)=\sum_{j=0}^{N}\binom{N}{j}^{\alpha}
  \binom{N+j}{j}^{\beta}\varepsilon^j$에 대해 $\beta\ge3$이면
  $u(np^r-1)\equiv u(np^{r-1}-1)\pmod{p^{3r}}$라는 것이다([2] 서론 참조).
  우리 $F$는 $N\mapsto N-1$로 놓으면 $\binom{N-1+k}{k}^m$ 꼴이라
  $\alpha=0$, $\beta=m$에 가깝지만, 가중치 $(N+2k)/N$와 절단 상한
  $KN$($N-1$이 아님)이 달라 Coster 정리의 따름정리가 아니다.
  대신 위 증명은 Coster식 방법($p\mid k$ 분리 + Jacobsthal)을
  쓰되, 가중치가 단계 간에 정확히 일치해 오히려 더 단순하다.
- $m=3$에서도 위 2단계($p\mid k$ 항 비교)는 그대로 성립한다
  (경우 $v<s$에서 하한이 $3+3s\ge3r$). $m=3$의 어려움은 오직
  1단계의 $p\nmid k$ 항 합 상쇄에 있다.
- 증명은 임의의 정수 $K\ge1$과 $\varepsilon=\pm1$의 모든 조합에서
  성립한다.

## 참고문헌

[1] On $p$-adic approximation of sums of binomial coefficients,
arXiv:1602.02632, https://arxiv.org/pdf/1602.02632
(Jacobsthal 강화형의 진술).

[2] Supercongruences for Apéry-like Numbers, arXiv:0906.3413,
https://ar5iv.labs.arxiv.org/html/0906.3413
(Coster의 일반형 진술, 서론 식 (3) 부근).
