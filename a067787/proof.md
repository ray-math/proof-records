# A067787 completeness of the list: pi(sigma(n)) = phi(n)

2026-12-29. Paper proof + computational certificate. No Lean formalization was done.

## Theorem

The positive integers n satisfying pi(sigma(n)) = phi(n) are exactly
3, 9, 34, 190, 224, 606, 680, 4128, 6996, 8928.

Note: OEIS A067787 contains no completeness conjecture sentence. This is not the
resolution of an explicit conjecture, but a proof of completeness of the list. Novelty is at the
level of "no proof found" (see novelty.md).

## 1. Interval condition

Put A(n) = prod_{p|n} p/(p-1) = n/phi(n) and s(n) = sigma(n)/n; then
phi(n) = n/A, sigma(n) = n s, and sigma(n)/phi(n) = A s.

Dusart (arXiv:1002.0442, Thm 6.9 (6.6)):
x/(log x - 1) <= pi(x) (x >= 5393), pi(x) <= x/(log x - 1.1) (x >= 60184).

If sigma(n) >= 60184 and pi(sigma(n)) = phi(n), then

  log sigma(n) - 1.1 <= A s <= log sigma(n) - 1.        (*)

If sigma(n) < 60184 then n < 60184, and a direct sieve (n <= 200000) confirmed that
the only solutions are the 10 above (enumerate2.cpp).

## 2. The m/t decomposition and omega(t) <= 18

Write n = m t, where all prime factors of m are <= 83 and all prime factors of t are > 83 (t = 1 allowed).
Subscripts m, t denote the A, s values of each part. A = A_m A_t, s = s_m s_t.

Let q_1 < q_2 < ... be the primes greater than 83, put omega = omega(t),
Ahat(omega) = prod_{i<=omega} (q_i/(q_i-1))^2, and
Slog(omega) = sum_{i<=omega} log q_i. Sorting the distinct prime factors r_i of t,
we have r_i >= q_i, so

  A_t s_t <= Ahat(omega),   log t >= Slog(omega).        (1)

(The A s factor for each prime power is (r/(r-1)) * sfac < (r/(r-1))^2, and
r/(r-1) is a decreasing function.)

Also A_m <= prod_{p<=83} p/(p-1) = 8.13325..., and s_m is smaller than the same product, so
A_m s_m < 66.15. Solving (*) for log t gives

  log t < D_m + A_m s_m (A_t s_t - 1) + 1.1,  D_m = A_m s_m - log sigma(m)

and since D_m <= A_m s_m, log t < 66.15 * Ahat(omega) + 1.1.
Combined with (1), we need Slog(omega) < 66.15 Ahat(omega) + 1.1.

omega >= 19 is impossible:
- 19 <= omega <= 44: in the directly computed table, Slog - 66.15 Ahat - 1.1 >= 2.79 > 0.
- omega >= 45: q = q_omega >= 337. Ahat(omega) <= [P(q)/P(83)]^2
  (P(x) = prod_{p<=x} p/(p-1)), and by Rosser-Schoenfeld
  P(x) < e^gamma log x (1 + 1/(2 log^2 x)) (x >= 286), P(83) > 8.13,
  e^gamma < 1.7811, so Ahat <= 0.0495 (log q)^2.
  Meanwhile Slog = theta(q) - theta(83), theta(83) < 74.67, and by
  Dusart |theta(x) - x| < 3.965 x/log^2 x (x >= 2), so
  Slog >= 0.882 q - 74.67 (q >= 337). 0.882 q - 74.67 > 3.28 (log q)^2 + 1.1
  >= 66.15 Ahat + 1.1, and the difference between the two sides increases for q >= 337.

Hence omega(t) <= 18 and A_t s_t <= Ahat(18) = 1.3292....

## 3. Enumerating m (DFS with pruning)

Enumerate the exponent vector of m over primes <= 83 by DFS. In a partial state,
C = (current A s) * (prod p/(p-1) over the remaining primes)^2 is an upper bound for the final A_m s_m, and
the current partial value logs of log sigma(m) is a lower bound for the final log sigma(m).
For the final D = A_m s_m A_t s_t - log sigma(m) - log sigma(t),
since log sigma(t) >= Slog(omega),

  D <= max_{omega<=18} [C Ahat(omega) - Slog(omega)] - logs =: G(C) - logs.

If G(C) <= logs - 1.1, this contradicts the lower bound D >= -1.1 from (*), so we prune.
Stopping condition in the direction of increasing exponent: raising the exponent further, C is bounded by
C_max = A2 s/(1-1/p) * Mn^2 and the lower bound logs grows to at least log n2 + log s, so if
G(C_max) <= log n2 + log s - 1.1, all subsequent exponents are pruned.
Since G(C) <= 66.15, exponents are already cut off around e <= 97.
Since log sigma(m) < 67.25, m, phi, and sigma lie within u128 range.
A floating-point margin EPS = 1e-9 was allowed (accumulated error is at the 1e-11 level).

Result: nodes = 762,050,392, leaves = 626,614, maximum D_m value 8.562402.
For each leaf, log t < D_m + A_m s_m (Ahat(omega)-1) + 1.1, and only omega with
Slog(omega) <= log t are possible, so overall log t <= 10.906306,
i.e. t <= 54,520. All 83-rough numbers t <= 100,000 were generated recursively
(12,146 of them; including forms such as p^2 q).

For the lower bound on log t in pair enumeration we used log t > D_m + 1 - log Ahat(omega_max)
(because log s_t <= log(A_t s_t) <= log Ahat(omega)).
Among all (m, t) pairs, 126,909 candidates satisfied (*) in the interval widened by a margin of 1e-7.

## 4. Candidate elimination, stage 1: Axler bounds and exact pi (small sigma)

Axler (arXiv:1409.1780, Thm 1.1/1.2): an upper bound for pi(x) for x > 1, and
a lower bound for pi(x) for x >= 1,332,450,001 (coefficients in the code pi_upper/pi_lower).
Among candidates with sigma >= 1,332,450,001, those whose phi lies outside this interval are eliminated
(with a relative margin of 1e-12 applied). For candidates with smaller sigma, pi(sigma) was
computed exactly with the Lehmer algorithm (verified against known values such as
pi(10^9) and pi(19,035,709,163); see check in exact.cpp). There were no solutions.

Remaining candidates: 911 (survivors2.txt, maximum sigma 2.41e18, log sigma <= 42.4).

## 5. Candidate elimination, stage 2: theta integral bounds

x0 = 19,035,709,163, pi(x0) = 841,508,302 (exact Lehmer computation).
The 133 candidates with sigma <= x0 were eliminated by exact Lehmer computation (no solutions).

For x > x0, partial summation gives

  pi(x) - pi(x0) = theta(x)/log x - theta(x0)/log x0
                   + int_{x0}^x theta(t)/(t log^2 t) dt.

- theta(x0): Axler 2017 (arXiv:1703.08032, Thm 1.1)
  |theta(t) - t| <= 0.15 t/log^3 t (lower bound for t >= x0, upper bound for t > 1).
- theta(t) - t (t >= x0): combining Broadbent et al. (arXiv:2002.11068, Table 8)
  |psi(t) - t| < eps(b,b') t (e^b <= t <= e^b') with
  Dusart's psi - theta bound (0.9999 sqrt(t) < psi(t)-theta(t)
  < (1+1.47e-7) sqrt(t) + 1.78 t^{1/3}) gives
    -eps t - (1+1.47e-7) sqrt(t) - 1.78 t^{1/3}
      < theta(t) - t < eps t - 0.9999 sqrt(t).
  eps values by interval: [23,24): 9.52229e-6, [24,25): 5.77556e-6,
  [25,30): 3.50306e-6, [30,35): 2.87549e-7, [35,40): 2.36034e-8,
  [40,45): 1.93378e-8, [45,50): 1.09073e-8, [50,100): 1.11990e-9.
- The integral was computed by Simpson's rule after the substitution u = log t, splitting at the eps
  discontinuities (N=4000 per interval).
  The coefficient 1.04 on the sqrt/cbrt terms covers (1+1.47e-7) + 1.78 e^{-u/6} (u >= 23.67).
  The final interval was widened by 10000 + 1e-11 * (interval value) (margin for numerical integration error).
- Intersection was taken with the interval built from Axler's 0.15/log^3 bound.

Result: 775 of the 911 eliminated, 136 remaining (remain.txt, maximum sigma 1.43e15).

## 6. Candidate elimination, stage 3: exact pi (large sigma)

For the remaining 136, pi(sigma) was computed exactly with the Lehmer algorithm
(including the period-30030 pattern for small s) (exact.cpp, exact_results.txt).
Verified against the known values pi(10^9)=50847534, pi(19,035,709,163)=841508302,
pi(10^11)=4118054813, pi(10^12)=37607912018, pi(10^14)=3204941750802. The Lehmer sieve range was set to 5e7, at least sqrt(sigma).
Result: pi(sigma) != phi(n) for all 136 (hits=0, exact_results.txt). The closest case was
pi(sigma)-phi(n)=8 at n=19870583040.

## Files

- enumerate2.cpp / survivors2.txt: stages 1-4
- filter7.cpp / filter7.out / remain.txt: stage 5
- exact.cpp / exact_results.txt: stage 6
- novelty.md: novelty recheck

## Sober assessment

The result is small. It is a routine completeness result closing one OEIS list using
standard explicit bounds and a computational certificate, and since there is no explicit
conjecture statement, it is not "solving a conjecture."
The proof level is paper proof + C++ computational certificate, with no Lean formalization.
