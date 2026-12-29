# A067787 목록 완전성: pi(sigma(n)) = phi(n)

2026-12-29. 종이 증명 + 계산 인증서. Lean 형식화는 하지 않았다.

## 정리

pi(sigma(n)) = phi(n)을 만족하는 양의 정수 n은 정확히
3, 9, 34, 190, 224, 606, 680, 4128, 6996, 8928 뿐이다.

주의: OEIS A067787에는 완전성 conjecture 문장이 없다. 이것은 명시적 추측의
해결이 아니라 목록 완전성 증명이다. 신규성은 "증명을 못 찾음" 수준이다
(novelty.md 참조).

## 1. 구간 조건

A(n) = prod_{p|n} p/(p-1) = n/phi(n), s(n) = sigma(n)/n으로 두면
phi(n) = n/A, sigma(n) = n s, sigma(n)/phi(n) = A s이다.

Dusart (arXiv:1002.0442, Thm 6.9 (6.6)):
x/(log x - 1) <= pi(x) (x >= 5393), pi(x) <= x/(log x - 1.1) (x >= 60184).

sigma(n) >= 60184이고 pi(sigma(n)) = phi(n)이면

  log sigma(n) - 1.1 <= A s <= log sigma(n) - 1.        (*)

sigma(n) < 60184이면 n < 60184이고, 직접 체(n <= 200000)로 해는 위 10개뿐임을
확인했다 (enumerate2.cpp).

## 2. m/t 분해와 omega(t) <= 18

n = m t, m은 소인수가 모두 <= 83, t는 소인수가 모두 > 83 (t = 1 허용).
아래첨자 m, t는 각 부분의 A, s 값을 뜻한다. A = A_m A_t, s = s_m s_t.

q_1 < q_2 < ...를 83보다 큰 소수들이라 하고 omega = omega(t),
Ahat(omega) = prod_{i<=omega} (q_i/(q_i-1))^2,
Slog(omega) = sum_{i<=omega} log q_i로 둔다. t의 서로 다른 소인수 r_i를
정렬하면 r_i >= q_i이므로

  A_t s_t <= Ahat(omega),   log t >= Slog(omega).        (1)

(각 소인수 거듭제곱의 A s 인자는 (r/(r-1)) * sfac < (r/(r-1))^2이고
r/(r-1)은 감소함수이다.)

또 A_m <= prod_{p<=83} p/(p-1) = 8.13325..., s_m도 같은 곱보다 작으므로
A_m s_m < 66.15이다. (*)를 log t에 대해 풀면

  log t < D_m + A_m s_m (A_t s_t - 1) + 1.1,  D_m = A_m s_m - log sigma(m)

이고 D_m <= A_m s_m이므로 log t < 66.15 * Ahat(omega) + 1.1이다.
(1)과 결합하면 Slog(omega) < 66.15 Ahat(omega) + 1.1이 필요하다.

omega >= 19는 불가능하다:
- 19 <= omega <= 44: 직접 계산 표에서 Slog - 66.15 Ahat - 1.1 >= 2.79 > 0.
- omega >= 45: q = q_omega >= 337. Ahat(omega) <= [P(q)/P(83)]^2
  (P(x) = prod_{p<=x} p/(p-1))이고, Rosser-Schoenfeld
  P(x) < e^gamma log x (1 + 1/(2 log^2 x)) (x >= 286), P(83) > 8.13,
  e^gamma < 1.7811이므로 Ahat <= 0.0495 (log q)^2.
  한편 Slog = theta(q) - theta(83), theta(83) < 74.67,
  Dusart |theta(x) - x| < 3.965 x/log^2 x (x >= 2)이므로
  Slog >= 0.882 q - 74.67 (q >= 337). 0.882 q - 74.67 > 3.28 (log q)^2 + 1.1
  >= 66.15 Ahat + 1.1이고 양변 차이는 q >= 337에서 증가한다.

따라서 omega(t) <= 18, A_t s_t <= Ahat(18) = 1.3292...이다.

## 3. m 열거 (DFS 가지치기)

m의 지수 벡터를 소수 <= 83에 대해 DFS로 열거한다. 부분 상태에서
C = (현재 A s) * (남은 소수들의 prod p/(p-1))^2는 최종 A_m s_m의 상한이고,
현재 log sigma(m) 부분값 logs는 최종 log sigma(m)의 하한이다.
최종 D = A_m s_m A_t s_t - log sigma(m) - log sigma(t)에 대해
log sigma(t) >= Slog(omega)이므로

  D <= max_{omega<=18} [C Ahat(omega) - Slog(omega)] - logs =: G(C) - logs.

G(C) <= logs - 1.1이면 (*)의 하한 D >= -1.1과 모순이라 가지치기한다.
지수 증가 방향의 중단 조건: 지수를 더 올리면 C는 C_max = A2 s/(1-1/p) * Mn^2 이하로
유계이고 logs 하한은 log n2 + log s 이상으로 커지므로, G(C_max) <= log n2 + log s - 1.1이면
이후 지수는 전부 가지치기된다. G(C) <= 66.15라 지수는 e <= 97 정도에서 이미 끊긴다.
log sigma(m) < 67.25이므로 m, phi, sigma는 u128 범위 안이다.
부동소수점 여유 EPS = 1e-9를 뒀다 (누적 오차는 1e-11 수준).

결과: nodes = 762,050,392, leaves = 626,614, D_m 최대값 8.562402.
각 leaf마다 log t < D_m + A_m s_m (Ahat(omega)-1) + 1.1이고
Slog(omega) <= log t인 omega만 가능하므로, 전체에서 log t <= 10.906306,
즉 t <= 54,520이다. t <= 100,000인 83-rough 수를 재귀로 전부 생성했다
(12,146개; p^2 q 같은 형태 포함).

쌍 열거의 log t 하한은 log t > D_m + 1 - log Ahat(omega_max)를 썼다
(log s_t <= log(A_t s_t) <= log Ahat(omega)이기 때문이다).
각 (m, t) 쌍 중 (*)를 여유 1e-7로 넓힌 구간에서 만족하는 후보는
126,909개였다.

## 4. 후보 제거 1단계: Axler bound와 정확한 pi (작은 sigma)

Axler (arXiv:1409.1780, Thm 1.1/1.2): x > 1에서 pi(x) 상한,
x >= 1,332,450,001에서 pi(x) 하한 (계수는 코드 pi_upper/pi_lower).
sigma >= 1,332,450,001인 후보 중 phi가 이 구간 밖이면 제거한다
(상대 여유 1e-12 적용). sigma가 그보다 작은 후보는 Lehmer 알고리즘으로
pi(sigma)를 정확히 계산했다 (pi(10^9), pi(19,035,709,163) 등 알려진 값으로
검증; exact.cpp의 check 참조). 해는 없었다.

남은 후보: 911개 (survivors2.txt, sigma 최대 2.41e18, log sigma <= 42.4).

## 5. 후보 제거 2단계: theta 적분 bound

x0 = 19,035,709,163, pi(x0) = 841,508,302 (Lehmer 정확 계산).
sigma <= x0인 후보 133개는 Lehmer 정확 계산으로 제거했다 (해 없음).

x > x0에서는 부분합산으로

  pi(x) - pi(x0) = theta(x)/log x - theta(x0)/log x0
                   + int_{x0}^x theta(t)/(t log^2 t) dt.

- theta(x0): Axler 2017 (arXiv:1703.08032, Thm 1.1)
  |theta(t) - t| <= 0.15 t/log^3 t (t >= x0에서 하한, t > 1에서 상한).
- theta(t) - t (t >= x0): Broadbent et al. (arXiv:2002.11068, Table 8)
  |psi(t) - t| < eps(b,b') t (e^b <= t <= e^b')와
  Dusart psi - theta bound (0.9999 sqrt(t) < psi(t)-theta(t)
  < (1+1.47e-7) sqrt(t) + 1.78 t^{1/3})를 결합하면
    -eps t - (1+1.47e-7) sqrt(t) - 1.78 t^{1/3}
      < theta(t) - t < eps t - 0.9999 sqrt(t).
  eps 구간값: [23,24): 9.52229e-6, [24,25): 5.77556e-6,
  [25,30): 3.50306e-6, [30,35): 2.87549e-7, [35,40): 2.36034e-8,
  [40,45): 1.93378e-8, [45,50): 1.09073e-8, [50,100): 1.11990e-9.
- 적분은 u = log t 치환 후 eps 불연속점에서 나눠 Simpson (구간당 N=4000).
  sqrt/cbrt 항 계수 1.04는 (1+1.47e-7) + 1.78 e^{-u/6} (u >= 23.67)를 덮는다.
  최종 구간은 10000 + 1e-11 * (구간값)만큼 넓혔다 (수치적분 오차 여유).
- Axler 0.15/log^3 bound로 만든 구간과 교집합을 취했다.

결과: 911개 중 775개 제거, 136개 남음 (remain.txt, sigma 최대 1.43e15).

## 6. 후보 제거 3단계: 정확한 pi (큰 sigma)

남은 136개는 Lehmer 알고리즘 (작은 s에 대한 주기 30030 패턴 포함)으로
pi(sigma)를 정확히 계산했다 (exact.cpp, exact_results.txt).
알려진 값 pi(10^9)=50847534, pi(19,035,709,163)=841508302,
pi(10^11)=4118054813, pi(10^12)=37607912018, pi(10^14)=3204941750802로 검증했다. Lehmer 체 범위는 sqrt(sigma) 이상인 5e7로 잡았다.
결과: 136개 전부 pi(sigma) != phi(n) (hits=0, exact_results.txt). 가장 가까운 경우는 n=19870583040에서 pi(sigma)-phi(n)=8이었다.

## 파일

- enumerate2.cpp / survivors2.txt: 1-4단계
- filter7.cpp / filter7.out / remain.txt: 5단계
- exact.cpp / exact_results.txt: 6단계
- novelty.md: 신규성 재확인

## 냉철 평가

성과는 작다. 표준 명시적 bound와 계산 인증서로 OEIS 목록 하나를 닫는
routine한 완전성 결과이며, 명시적 추측 문장이 없어 "추측 해결"이 아니다.
증명 수준은 종이 증명 + C++ 계산 인증서이고 Lean 형식화는 없다.
