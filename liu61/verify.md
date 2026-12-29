# Liu 6.1 B branch 적대적 검증

확인일: 2026-12-29. 대상: `proof-b.md`, `t-identities.md`, `t13.md`, `numeric.md`.

## 결론 먼저

- **치명적인 수학 오류나 반례는 찾지 못했다.** 전개식, $k$ 합 collapse,
  T1·T2·T3의 핵심 계산은 모두 맞는 것으로 보인다.
- 그러나 **현재 문서 4개만으로는 완성된 증명이 아니다.** 빈틈은 주로
  (1) digit-splitting 전개식의 유도 생략, (2) $\psi_p$ Taylor 정수성
  인용 (iv)의 근거 부족, (3) 경계 경우와 계수 정수성의 짧은 정당화 생략이다.
- 특히 (iv)는 "국소해석성"만으로는 따라오지 않는다. 다만 실제로 필요한
  특수한 경우들은 아래처럼 초등적인 단계합으로 대체할 수 있어 수리가 가능하다.
- 성공 가능성: **주장 자체가 참일 가능성 99% 이상**(넓은 수치 검증),
  아래 수리를 마쳐 B branch 증명을 완성할 가능성 **약 90–95%**,
  현재 원고를 무수정으로 완성 증명으로 인정받을 가능성은 **약 65–75%**.

독립 수치 재확인(증명은 아님): $\psi_p$ 단계합의 2차 차분
$\psi_p(a+hp)-\psi_p(a)-h(\psi_p(a+p)-\psi_p(a))\in p^2\mathbb Z_{(p)}$
($h=2,3$)를 $p\le31$, 여러 유리수 $a$에서 확인했고, 대각항 비율과
정확한 비율식을 각각 작은 범위에서 재확인했다. 실패는 없었다.

## 단계별 판정

| 단계 | 판정 |
|---|---|
| $K=pk+t$ 밴드 분해, valuation | 맞음. 경우 명시 필요(아래 2번) |
| 대각항·band I 다음 항·band II 전개 | 식은 맞음. 유도가 스케치뿐(아래 1번) |
| $M_1,M_2$ collapse와 계수 조립 | 맞음. $\sigma_1$ 정의가 T1 mod $p$를 전제함 |
| T2 (Legendre 생성함수 + Bernoulli) | 맞음. 표준 사실 인용만 정리하면 됨 |
| 핵심 항등식 (★) 이동·$V$ 보조정리·경계 | 맞음. $\psi_p$ 사실의 인용 범위 정리 필요 |
| $F(x)$ 주기성 트릭으로 T1 | 맞음 |
| $\Theta(\varepsilon)$ 미분 + $\sum P_t/t^2=-2H_m^2$로 T3 | 맞음. (iv) 사용 부분은 대체 가능(아래 3번) |

## 빈틈 1: 전개식 유도가 문서에 없다

`numeric.md` §2와 `proof-b.md`는 전개식을 제시하고 수치로 확인했지만,
유도는 "넣으면 된다" 수준이다. 다음을 실제로 써야 한다.

- 정확한 비율식: $m!=p^{\lfloor m/p\rfloor}\lfloor m/p\rfloor!\,F(m)$를
  세 팩토리얼에 적용하면 바로 나온다. 이때 항이 존재하면 $a\ge c$임
  ($3t\le ap$)을 먼저 말해야 $(a-c)!$가 의미를 갖는다.
- $F(mp+r)\equiv((p-1)!)^m r!(1+mpH_r)\pmod{p^2}$: 블록마다
  $\prod_{r<p}(qp+r)\equiv(p-1)!(1+qpH_{p-1})$이고
  $H_{p-1}\equiv0\pmod p$임을 써야 한다.
- Wilson quotient 상쇄: $(p-3t)!$ 전개
  $\prod_{i=1}^{3t-1}(p-i)\equiv(-1)^{3t-1}(3t-1)!(1-pH_{3t-1})\pmod{p^2}$와
  $H_{p-3t}\equiv H_{3t-1}\pmod p$를 넣으면 $w$가 실제로 상쇄되고
  $a(q_3-H_{3t-1})-3kH_t$가 나온다(직접 계산으로 확인함).
  band II 부호도 $(2p-3t)!$와 $(3t-p-1)!$의 Wilson 관계에서 나와야 한다.
- 대각항: 인용 형태를 정확히 해야 한다. 필요한 것은 차이 형태가 아니라
  비율 형태
  $\binom{ap}{bp}/\binom{a}{b}=1+O(p^{3+v_p(ab(a-b))})$ ($p>3$, $a>b>0$,
  Jacobsthal–Ljunggren)이다. `proof-b.md`의 "Gorodetsky Lemma 4.1" 인용은
  확인되지 않았으니 이 고전 결과로 교체하는 편이 안전하다.
  $b=0$ 또는 $b=a$인 인자($k=0$, $a=0$)는 비율이 자명히 $1$이라 따로 말해야 한다.

## 빈틈 2: 경우 나누기 명시 부족 (누락은 아님)

- $k>n/3$인 $k$에서는 $u_{np}$ 쪽 항도 없으므로($3(pk+t)\le np$ 불가)
  합은 $k\le n/3$으로 제한된다는 말이 필요하다.
- $a=0,1$이면 band II 항이 없고 $a(a-1)=0$과 일치, $a=0$이면 band I도 없다.
  전개식을 모든 $a$에 균일하게 쓰면 `proof-b.md`의 $v_p(a)$ 경우 나누기는
  불필요해진다. 유지한다면 $v_p(a)=1$ 경우의 상쇄가 T1 mod $p$와 같음을
  명시해야 한다(현재는 (A)의 mod $p$ 부분이라고만 함).
- $n=1$이면 $u_0=1$ 정의가 필요하고, $T(N,K)=0$ ($3K>N$) 규약이
  $aT(n,k)=3nT(n-1,k)$의 $a=0$ 경우에 쓰인다.
- $q_3,r_3$는 base-$p$ 자릿수(또는 대표원) 규약을 정해야
  $(A_m-q_3)/p$, $\sigma_1=(S_1-q_3)/p$가 잘 정의된다.
  `proof-b.md`의 $Q=(3^{p-1}-1)/p$와 $q_1=Q\bmod p$ 표기는
  $\ell=\sigma_1-r_3$ 관계가 숨어 있어 혼동하기 쉽다.
  (A)(B)(C)와 T1·T2·T3의 대응 자체는 맞다.
- $p=5$에서도 Wolstenholme, $\sum_{t<p}1/t^2\equiv0$, Bernoulli $n=3$,
  Glaisher, $\log/\exp$가 모두 성립함을 한 번 확인해 두면 좋다.

## 빈틈 3: $\psi_p$ Taylor 정수성 (iv) — 가장 약한 인용

`t13.md` §0의 (iii) "$\Gamma_p$ 미분 가능, $\psi_p$ 연속"만으로는
$\psi_p'$의 존재, $\psi_p(\mathbb Z_p)\subset\mathbb Z_p$,
그리고 (iv) $\psi_p(x+ph)\equiv\psi_p(x)+ph\psi_p'(x)\pmod{p^2}$가
따라오지 않는다. 국소해석성만으로도 부족하다: 예컨대
$f(x)=((x-a)/p)^p$는 해석적이고 $a+p\mathbb Z_p$에서 $\mathbb Z_p$ 값을
가지며 $f'(a)=0$이지만 $f(a+p)=1\not\equiv f(a)\pmod{p^2}$이다.
즉 (iv)는 $\Gamma_p$ 고유의 계수 추정치(Morita–Barsky형)이며,
문헌의 정확한 정리 번호를 대지 못하면 인용으로 인정받기 어렵다.
Washington §5나 Robert를 "후보"로 적어 둔 현재 상태는 미완이다.

다행히 **필요한 경우는 (iv) 전체가 아니다.** 함수방정식에서 얻는
단계합 $\psi_p(a+N)-\psi_p(a)=\sum_{j<N}f(a+j)$
($f(x)=1/x$ 단위, $0$이면 $x\in p\mathbb Z_p$)으로 대체된다.

- 경계 경우 $u\in p\mathbb Z_p$: 정수 $k\ge0$에 대해
  $\psi_p(kp)-\psi_p(0)=\sum_{q<k}\sum_{r=1}^{p-1}1/(qp+r)
  \equiv\sum_q[H_{p-1}-qpH_{p-1}^{(2)}]\equiv0\pmod{p^2}$
  (Wolstenholme + $H_{p-1}^{(2)}\equiv0\pmod p$).
  $kp$가 $p\mathbb Z_p$에 조밀하고 $\psi_p$가 연속(국소해석성)이면
  $\psi_p(u)-\psi_p(0)\in p^2\mathbb Z_p$이다.
  $\psi_p(0)$ 자체의 정수성은 필요 없다(조합에서 상쇄).
- T3의 $\Theta(p)\equiv\Theta(0)$: 필요한 것은
  $[\psi_p(1/3+p)-\psi_p(1/3)]+[\psi_p(2/3+p)-\psi_p(2/3)]
  -2[\psi_p(1+2p)-\psi_p(1)]\in p^2\mathbb Z_p$뿐이다.
  앞의 두 합은 $A=j+1/3$와 $p-A$를 짝지으면
  $1/A+1/(p-A)\equiv-p/A^2\pmod{p^2}$이고,
  $\sum_{j}1/(j+1/3)^2$ (특이항 제외)는 mod $p$에서
  $9\sum_{r=1}^{p-1}1/r^2\equiv0$이라 전체가 $0\bmod p^2$이다.
  마지막 합은 $\sum_{r<p}[1/r+1/(p+r)]\equiv2H_{p-1}-pH_{p-1}^{(2)}
  \equiv0\pmod{p^2}$이다. $\psi_p'$가 전혀 필요 없다.

따라서 인용은 "$\Gamma_p$ 국소해석적(Morita–Barsky), 함수방정식, 반사공식"
까지로 줄이고 (iv)는 삭제하는 것이 안전하다. 반사공식 미분으로
$\psi_p(x)=\psi_p(1-x)$를 얻는 데는 $\Gamma_p$의 미분 가능성으로 충분하다.

## 빈틈 4: 짧은 정당화가 빠진 곳들 (전부 메울 수 있음)

- (★) 이동식: $b+t-1=0$인 예외 $a$에서는 항별 나눗셈이 안 되므로
  다항식/유리함수 항등식으로 확장한다는 말이 필요하다.
- $V(a,1+\delta)$ 전개와 $\Theta(\varepsilon)$의 $\mathbb Z_p$ 계수:
  분모 $(1+\delta)_t$, $(1+2\varepsilon)_t$의 역급수 계수가
  $\mathbb Z_{(p)}$에 있음을 한 줄로 보여야 한다($j<p$인 인자만 등장).
- $V(-s,c)=0$의 Chu–Vandermonde는 $(c)_s$가 단위인 조건에서 적용됨을 명시.
- $W(s)=S'(-s)+W(-s)$는 $\delta$ 전개 계수 비교임을 명시.
- 생성함수 적분($A_m,B_m,\sum P_t/t^2$): 적분 순서 교환, 치환의 가지
  ($0<t<1$ 실수 구간에서 계산), $\mathrm{Li}_2$ 반사공식,
  $\sum H_m^2x^m=[\mathrm{Li}_2(x)+(\log(1-x))^2]/(1-x)$의 출처가 필요하다.
  계산 자체는 직접 재계산해 모두 맞음을 확인했다.
- T2의 Bernoulli: $B_{p-2}(x)\in\mathbb Z_{(p)}[x]$인 이유
  (von Staudt–Clausen, $j\le p-2$), Faulhaber의 $k_r=0$ 경우,
  배가공식 인용을 명시하면 된다.
- Glaisher $H_{\lfloor p/3\rfloor}\equiv-\frac32q_p(3)\pmod p$는
  표준 결과로 인용 가능하나 출처를 달아야 한다.

## 수리 순서 제안

1. 전개식 유도를 `numeric.md` §2 자리에 완전한 증명으로 교체
   (정확한 비율식, $F$ 전개, Wilson 상쇄, 대각항 Jacobsthal 비율 형태).
2. `t13.md` §0에서 (iv) 삭제, 위 단계합 논증으로 경계와 §3 교체.
   인용은 Morita–Barsky 국소해석성 + 함수방정식 + 반사공식으로 한정.
3. 경우 명시($k$ 범위, $a<c$, $n=1$, $q_3/r_3$ 규약)와 빈틈 4의 한 줄 정당화 추가.
4. `proof-b.md`는 구버전(A)(B)(C) 문서임을 표시하거나 T1·T2·T3 문서로 대체.

이 수리 후에는 남은 위험이 표준 인용의 정확한 출처 표기뿐이라
완성 가능성을 90–95%로 본다.
