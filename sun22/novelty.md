# Sun Conjecture 22 (2.23) 일반 홀수 n — 신규성 관문 판정

확인일: 2026-12-29

대상 주장: $p>5$ 소수, $n$ 홀수,
$F(n)=\sum_{k\le (n-1)/2}(42k+5)\binom{2k}{k}^3/4096^k$,
$C_n=\binom{n-1}{(n-1)/2}16^{-(n-1)/2}$, $\varepsilon=(-1)^{(p-1)/2}$일 때
$$\frac{F(pn)-\varepsilon pF(n)}{(pn)^4C_n^3}\equiv -\frac34\varepsilon\frac{\mathcal H_{p-1}}{p^2}\pmod{p^2}.$$

## 판정

**Li–Wang은 일반 홀수 $n$을 함의하지 않는다. 중단 사유 없음.**
검색 범위에서 일반 홀수 $n$은 여전히 미해결이며 신규성이 유지된다.
단, 같은 계열을 파는 선점 경쟁(Fong 파이프라인)이 활발하다.

## Li–Wang arXiv:2612.20892 원문 정독

Song-Xiao Li, Su-Dan Wang, *q-Analogues of Van Hamme's (K.2)
supercongruence and its refinement*, arXiv:2612.20892v1 (2026-12-13 제출,
확인일 현재 v1만 있음).

- **Theorem 1.1**: 홀수 $n$에 대해 반합(half sum)의 $q$-유사형이
  $[n]\Phi_n(q)^3$ 모듈러스로 성립. 우변은 $[n]$에 $(1-q)$ 거듭제곱
  보정을 붙인 단일 스케일 근사.
- **Theorem 1.3**: 전체합(full sum, $k\le n-1$)의 같은 모듈러스
  $q$-유사형 (추가 항 포함). Sun의 Euler 수 정련 (1.3)의 $q$-유사형.
- **Corollary 1.2 / 1.4**: $n=p^r$, $q\to1$ 특수화뿐이다.
  $F(p^r)\equiv 5p^r(-1)^{(p^r-1)/2}\pmod{p^{r+3}}$ 등.
- **§5**: Conjecture 5.1(Euler 정련의 $p^r$판), 5.2(Swisher (K.3):
  $F(p^r)\equiv\varepsilon pF(p^{r-1})\pmod{p^{4r}}$), 5.3(전체합
  Dwork형)을 **미해결 추측으로 제시**한다.

### 함의하지 않는 이유

1. **비교식이 없다.** 두 정리 모두 단일 스케일 $F(N)$의 근사일 뿐,
   $F(pn)-\varepsilon pF(n)$ 비교, $C_n^3$ 정규화, $\mathcal H_{p-1}/p^2$
   계수가 어디에도 없다.
2. **모듈러스가 $q\to1$에서 붕괴한다.** $[N]\Phi_N(q)^3$는 $q=1$에서
   $N\Phi_N(1)^3$가 되는데, $\Phi_N(1)=p$ ($N=p^r$)이고 $N$이 서로 다른
   소인수를 둘 이상 가지면 $\Phi_N(1)=1$이다. 따라서 $n$에 $p$ 아닌
   소인수가 있으면 $F(pn)$은 $\bmod pn$까지만 얻어진다. 선행항
   $5pn$은 $\varepsilon pF(n)$의 선행항과 상쇄되지만 오차는 $O(pn)$에
   머물러, 주장이 요구하는 $(pn)^4C_n^3p^2$ 정밀도와 계수 결정에는
   한참 못 미친다. $n=p^{r-1}$인 경우에도 Corollary는 차이를
   $\bmod p^{r+3}$까지만 주며 필요한 $p^{4r}$ 수준과 거리가 멀다.
3. **저자 스스로 약한 경우를 추측으로 남겼다.** Sun (2.23)의
   $n=p^{r-1}$ 경우는 (K.3)보다 강하므로, Li–Wang 정리가 (2.23)을
   함의했다면 같은 논문 §5에서 Conjecture 5.2를 미해결로 제시할 수
   없다. (저자가 함의를 놓쳤을 가능성까지 배제하는 논증은 아니나,
   위 1·2의 모듈러스 계산이 직접 특수화 경로가 없음을 보인다.)
4. 단, §2의 $q$-WZ 쌍 (2.1)은 도구로서는 강력하다: isitsolved 노트는
   그 $q=1$ 경우에서 정확한 항등식 $F(n)=nC_n^3(2T_n-3)$를 얻어
   $n=p^{r-1}$ 경우를 증명했다. 이는 정리들의 함의가 아니라 추가
   작업이며, 일반 $n$까지는 닿지 않았다.

## 시작 직전 신규성 재확인 (2026-12-29)

- **isitsolved iis:2612.01590** (*A proof of Swisher's (K.3)
  supercongruence*): Version 2 (2026-12)가 최신으로 확인됨 (v3 없음).
  $n=p^{r-1}$ 경우를 $\bmod p^2$까지 증명하고, 초록·서론에서
  "general odd $n$ remains open", $n=1$은 Hu에게 귀속됨을 명시.
- **Fong Zenodo (2026-12-20)**, DOI 10.5281/zenodo.25424137:
  (K.3), 즉 $n=p^{r-1}$ 반합 경우만. Lean 검증 포함.
- **Fong 후속 Zenodo (2026-12-27)**, DOI 10.5281/zenodo.25672163:
  Li–Wang Conjecture 5.3, 즉 **전체합** $S(p^r)$의 Dwork형
  $\bmod p^{3r+1}$ 증명. 반합·일반 $n$이 아니므로 (2.23)과 무관.
- 짝 급수 $(21k+8)\binom{2k}{k}^3$ 전체합에서는 일반 배수 $m$ 결과가
  있으나 급수·합 범위가 달라 본 주장과 별개.
- "Sun Conjecture 22 (2.23) general odd n proof" 류 검색에서 위
  isitsolved 노트 외 일반 $n$ 증명은 발견되지 않음.

## 결론

- 함의 여부: **아니오** → 즉시 중단 판정 해당 없음.
- 신규성: 일반 홀수 $n$ (2.23)은 확인일 현재 미해결로 보이며 착수 가능.
- 위험: Fong 파이프라인이 12-20, 12-27에 연달아 같은 계열 결과를
  냈으므로 선점 경쟁이 실재한다. 착수한다면 속도 우선.
