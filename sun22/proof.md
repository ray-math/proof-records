# Sun Conjecture 22 — 일반 홀수 $n$ 증명

## 결론

$p>5$ 소수, $n\ge1$ 홀수, $\varepsilon=(-1)^{(p-1)/2}$,
$\mathcal H_{p-1}=\sum_{i=1}^{p-1}1/i$라 두면

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
\equiv -\frac34\,\varepsilon\,\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}
$$

가 성립한다. 여기서
$F(n)=\sum_{k=0}^{(n-1)/2}(42k+5)\binom{2k}{k}^3/4096^k$,
$C_n=\binom{n-1}{(n-1)/2}16^{-(n-1)/2}$이다.

핵심 관찰: 2026-12월 노트(iis:2612.01590,
https://isitsolved.com/journal/2612.01590/a-proof-of-swishers-k-3-supercongruence)
§7의 두 번째 정확 항등식과 이중근 인수분해는 임의의 $L$·임의의 홀수에 대해
이미 진술돼 있고, $n=p^{r-1}$ 제한은 그 뒤의 중간점 추정(Lemma 7.5)과
Theorem 3에만 걸려 있다. 그런데 그 추정의 증명은 $n$이 $p$의 거듭제곱이라는
사실을 전혀 쓰지 않는다. 아래에서 이를 $s=v_p(n)$ 하나로 통일해 다시 쓰면
$p\nmid n$인 경우($s=0$)와 $n=p^sm$인 경우가 한 번에 닫힌다.
$T_n$ 항등식 경로는 필요하지 않다.

아래에서 $O(p^a n^b)$는 $p$-진 부치가 $a+bs$ 이상인 양을 뜻한다
($s=v_p(n)$). 모든 합동은 $\mathbb Z_p$에서 읽는다.

## 1. 노트 §7에서 가져오는 사실들

홀수 $n$에 대해 $\sigma_n=(-1)^{(n-1)/2}$,
$a_n=\prod_{1\le i<n}\bigl(1-\frac{n}{2i}\bigr)=\sigma_nC_n$,
$\binom{n/2}{n}=a_n/2$,
$\mathcal B_L(X)=\sum_{0\le j<L}\binom{X}{j}^2$로 둔다.

**(A) 정확 항등식** (노트 Lemma 7.1, (7.2)):

$$
F(n)=\sigma_n\,n\,a_n\bigl[4\mathcal B_n(n/2)+a_n^2\bigr].
$$

**(B) 보간 급수** (노트 Lemma 7.2–7.3). $p\ge7$에서
$\mathcal L\in p^3\mathbb Z_p\langle X\rangle$는 홀함수이고,
$\gamma\in p^3\mathbb Z_p$와 $g_1,g_2\in\mathbb Z_p\langle X\rangle$가 있어

$$
\mathcal L'(X)=u_1+3\gamma X^2+p^5X^4g_1(X),\qquad
\rho(X):=e^{\mathcal L(2X)-2\mathcal L(X)}=1+6\gamma X^3+p^5X^5g_2(X),
$$

$$
\mathcal L'(X+1)-\mathcal L'(X)=p\sum_{i=1}^{p-1}\frac1{i+pX}.
$$

또 $E_n(X)=\prod_{1\le v<pn,\,p\nmid v}\bigl(1-\frac{pX}{v}\bigr)$에 대해
$E_n(X)=\exp(\mathcal L(n-X)+\mathcal L(X)-\mathcal L(n))$이므로
$E_n(n)=1$, $E_n'(n)=\mathcal L'(n)-\mathcal L'(0)$이고,

$$
\frac{a_{pn}}{a_n}=E_n(n/2)=\frac1{\rho(n/2)}.
$$

**(C) 이중근 인수분해** (노트 Lemma 7.4, 임의의 $L\ge1$):
$\Delta_L(X)=\mathcal B_{pL}(pX)-\rho(X)\mathcal B_L(X)$라 두면
$Q_L\in\mathbb Z_p\langle X\rangle$가 있어

$$
\Delta_L(X)=L^2\binom{X}{L}^2Q_L(X),
$$

이고 $Q_L$의 차수 $\ge3$인 계수는 모두 $p^5\mathbb Z_p$에 속한다.
증명 중의 인수분해
$\binom{pX}{pj+t}=\binom{X}{j}E_j(X)G_{j,t}(X)$,
$G_{j,t}(X)=\prod_{u=1}^{t}\frac{p(X-j)-u+1}{pj+u}$ ($G_{j,0}=1$)도 쓴다.

## 2. 중간점 추정: $v_p(Q_n(n/2))\ge5+3s$ (새 부분)

노트 Lemma 7.5는 $n=p^{r-1}$로 진술됐지만, 아래 증명은 임의의 양의 정수
$n$에서 그대로 된다.

**$X=0$에서의 값.** $\Delta_n$의 $X^2$ 계수는 $Q_n(0)$이다
($\binom{X}{n}^2=X^2/n^2+O(X^3)$). 한편
$\mathcal B_{pn}(pX)$의 $X^2$ 계수는 $p^2\sum_{1\le i<pn}i^{-2}$,
$\rho\mathcal B_n$의 그것은 $\sum_{1\le j<n}j^{-2}$이므로
($\rho=1+O(X^3)$, $\mathcal B_n=1+O(X^2)$) $i=pj$ 항이 소거돼

$$
Q_n(0)=p^2H_2(pn),\qquad
H_2(pn):=\sum_{\substack{1\le i<pn\\ p\nmid i}}\frac1{i^2}.
$$

(B)의 차분식을 미분해 $X=0,\dots,n-1$에 대해 합하면
$\mathcal L''(0)=0$ ($\mathcal L$ 홀함수)이므로
$\mathcal L''(n)=-p^2H_2(pn)$, 즉 $Q_n(0)=-\mathcal L''(n)$이다.
(B)를 미분하면 $\mathcal L''(n)=6\gamma n+O(p^5n^3)$이므로

$$
n^2Q_n(0)=-6\gamma n^3+O(p^5n^5). \tag{2.1}
$$

**$X=n$에서의 값과 도함수.** (C)를 $L=n+1$에 적용하면
$\binom{X}{n+1}$이 인수 $(X-n)$을 가지므로 $\Delta_{n+1}$은 $X=n$에서
이중근을 갖는다. 또

$$
\Delta_{n+1}(X)-\Delta_n(X)
=\sum_{t=0}^{p-1}\binom{pX}{pn+t}^2-\rho(X)\binom{X}{n}^2.
$$

(C)의 인수분해에서 $t\ge1$이면 $G_{n,t}$는 인수 $p(X-n)$을 포함하므로

$$
\Delta_{n+1}(X)-\Delta_n(X)
=\binom{X}{n}^2\bigl[E_n(X)^2-\rho(X)\bigr]+(X-n)^2h(X)
$$

($h\in\mathbb Q_p\langle X\rangle$)로 쓸 수 있다.
$c(X)=\binom{X}{n}^2$라 두면 $c(n)=1$, $\Delta_n(n)=n^2Q_n(n)$이고,
$X=n$에서의 값과 도함수를 비교하면 $c'(n)$ 항이 소거돼

$$
n^2Q_n(n)=\rho(n)-1,\qquad
n^2Q_n'(n)=\rho'(n)-2\bigl(\mathcal L'(n)-\mathcal L'(0)\bigr).
$$

(B)의 전개 $\rho(n)-1=6\gamma n^3+O(p^5n^5)$,
$\rho'(n)=18\gamma n^2+O(p^5n^4)$,
$\mathcal L'(n)-\mathcal L'(0)=3\gamma n^2+O(p^5n^4)$를 넣으면

$$
n^2Q_n(n)=6\gamma n^3+O(p^5n^5),\qquad
n^3Q_n'(n)=12\gamma n^3+O(p^5n^5). \tag{2.2}
$$

**중간점.** 차수 $\le2$인 다항식 $q$는
$4q(n/2)=q(0)+3q(n)-nq'(n)$을 만족한다. $Q_n$의 차수 $\ge3$ 계수는
$p^5\mathbb Z_p$에 속하고, 단항식 $X^k$ ($k\ge3$)에서 두 변의 차는
$\bigl(2^{2-k}-3+k\bigr)n^k$로 부치가 $ks\ge3s$ 이상이므로
(분모는 2의 거듭제곱이라 $p$ 단원)

$$
4Q_n(n/2)=Q_n(0)+3Q_n(n)-nQ_n'(n)+O(p^5n^3).
$$

양변에 $n^2$를 곱하고 (2.1), (2.2)를 넣으면
$(-6+18-12)\gamma n^3=0$이라

$$
4n^2Q_n(n/2)=O(p^5n^5),\qquad\text{즉}\qquad
v_p\bigl(Q_n(n/2)\bigr)\ge5+3s. \tag{2.3}
$$

$p\nmid n$이면 $Q_n(n/2)\in p^5\mathbb Z_p$이고, $p\mid n$이면 그만큼
더 강해진다. $C_n$이 $p$ 단원이 아니어도(예: $p=7$, $n=9$에서
$v_7(C_9)=1$) 아래 대수에서 $a_n^3$가 정확히 소거되므로 문제없다.

## 3. 차이의 정확식과 추정

$n$이 홀수이므로 $\sigma_{pn}=\varepsilon\sigma_n$이다.
(C)를 $L=n$, $X=n/2$에 적용하면
$\mathcal B_{pn}(pn/2)=\rho(n/2)\mathcal B_n(n/2)+\frac14n^2a_n^2Q_n(n/2)$이고,
$a_{pn}=a_n/\rho(n/2)$와 (A)를 $pn$과 $n$에 적용해 빼면
$\mathcal B_n(n/2)$ 항이 소거돼

$$
F(pn)-\varepsilon pF(n)
=\varepsilon\sigma_n pn\Bigl[a_{pn}^3-a_n^3
+a_{pn}a_n^2n^2Q_n(n/2)\Bigr].
$$

$C_n=\sigma_na_n$이므로 $(pn)^4C_n^3$로 나누면 ($x=n/2$)

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
=\frac{\varepsilon}{p^3n^3}
\left[\rho(x)^{-3}-1+\frac{n^2Q_n(x)}{\rho(x)}\right]. \tag{3.1}
$$

이제 $\delta=\rho(x)-1=6\gamma x^3+O(p^5n^5)$는 부치가 $3+3s$ 이상이고
$(1+\delta)^{-3}-1=-3\delta+O(\delta^2)$ (이항계수가 정수)이므로

$$
\rho(x)^{-3}-1=-18\gamma\Bigl(\frac n2\Bigr)^3+O(p^5n^5)
=-\frac94\gamma n^3+O(p^5n^5),
$$

여기서 $O(\delta^2)$의 부치 $6+6s\ge5+5s$를 썼다.
또 (2.3)에서 $n^2Q_n(x)/\rho(x)$의 부치는 $5+5s$ 이상이다.
따라서 (3.1)의 대괄호는 $-\frac94\gamma n^3+O(p^5n^5)$이고,

$$
\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}
=\varepsilon\lambda_p+O(p^{2+2s}),\qquad
\lambda_p:=-\frac{9\gamma}{4p^3}\in\mathbb Z_p. \tag{3.2}
$$

특히 좌변은 $p$-정수이다.

## 4. $\lambda_p$의 동정

$n=1$인 경우 §2에서 $Q_1(0)=p^2H_2(p)$이고
$Q_1(0)=-\mathcal L''(1)=-6\gamma+O(p^5)$이므로
$-6\gamma\equiv p^2H_2(p)\pmod{p^5}$, 즉

$$
\lambda_p=\frac38\cdot\frac{-6\gamma}{p^3}
\equiv\frac{3H_2(p)}{8p}\pmod{p^2},
\qquad H_j:=\sum_{i=1}^{p-1}\frac1{i^j}.
$$

조화합 쪽은 초등적이다. $p>5$이면 $H_4\equiv0\pmod p$
($\sum_{i\in\mathbb F_p^\times}i^{-4}=0$, $p-1\nmid4$)이고,
$i\mapsto p-i$ 치환과 전개
$(p-i)^{-3}\equiv-i^{-3}-3pi^{-4}\pmod{p^2}$에서
$2H_3\equiv-3pH_4\equiv0\pmod{p^2}$, 즉 $H_3\in p^2\mathbb Z_p$이다.
다시 $(p-i)^{-1}\equiv-i^{-1}-pi^{-2}-p^2i^{-3}-p^3i^{-4}\pmod{p^4}$를
합하면

$$
2\mathcal H_{p-1}\equiv-pH_2\pmod{p^4}
$$

($H_2\in p\mathbb Z_p$이므로 $\mathcal H_{p-1}\in p^2\mathbb Z_p$).
따라서 $\frac{H_2}{p}\equiv-\frac{2\mathcal H_{p-1}}{p^2}\pmod{p^2}$이고

$$
\lambda_p\equiv-\frac34\,\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}.
$$

(3.2)와 합치면 원하는 합동이 나온다. $\square$

## 5. 수치 검증

`verify.py`(같은 폴더)가 유리수 정확 계산으로 검사한다:
$p\in\{7,11,13,17,19,23,29,31\}$,
$n\in\{1,3,5,7,9,11,13,15,21,25,27,35,49\}$, $pn\le400$인 75개 경우.

- $\min v_p(\text{좌변}-\text{우변})=2$ — 합동이 $\bmod p^2$에서
  정확히 성립하고 일반적으로 더 강하지 않음.
- $\min\bigl(v_p(Q_n(n/2))-(5+3s)\bigr)=0$ — 추정 (2.3)이 sharp함.
- $p\mid n$인 경우(예: $(7,49)$에서 $v_7(Q)=11=5+3\cdot2$)와
  $C_n$이 $p$ 단원이 아닌 경우(예: $(7,9)$, $v_7(C_9)=1$) 모두 통과.

## 6. 의존성과 남은 확인

- 새 부분은 §2의 일반화와 §3의 정규화뿐이며, 막힌 지점은 없다.
  $p\nmid n$ 조각과 $n=p^sm$ 조각이 $s=v_p(n)$ 하나로 통일된다.
- 의존하는 것은 노트 §7의 Lemma 7.1–7.4뿐이다. 그 노트는 AI 보조로
  작성됐고 인간 심사를 받지 않았다고 명시돼 있으므로, 완전한 확신에는
  Lemma 7.2($\kappa=5$ 전개)와 Lemma 7.4(이중근 인수분해)의 독립 검독이
  남는다. 두 보조정리 모두 임의의 $L$·홀수 $n$으로 진술돼 있어
  일반화에 추가 가정이 필요하지는 않다.
- 성공 가능성: 노트 보조정리를 전제하면 증명은 완결(약 95% 이상).
  보조정리 자체의 오류 가능성까지 포함하면 약 85–90%로 본다.
