# A067787 adversarial verification record (2026-12-29)

## Fatal errors found in the first audit (all fixed and rerun)

1. Missing t generation: only p^e, pq, pqr were generated, so forms such as p^2q were missing.
   -> Proved omega(t)<=18 + derived t<=54,520 by G pruning, and generated all rough numbers t<=100,000 recursively (12,146, agreeing with an independent Python count).
2. Lehmer phi shortcut error: the condition s^2<=x was false, so pi(10^7) was wrong and pi(x0) was wrong too.
   -> Fixed the condition to s>=pi(sqrt(x)). Verified with pi(10^9), pi(19,035,709,163)=841,508,302,
   pi(10^11), pi(10^12), pi(10^14)=3,204,941,750,802.
   In the exact computation, the sieve range was set to at least sqrt(sigma) (5e7) and integer roots were used.
   (It was also confirmed that an insufficient sieve range causes an out-of-range access into the primes array and crashes.)
3. Circularity between the t bound and DFS: the assumption FT=1.10 was circular with the t bound.
   -> Proved omega(t)<=18 independently using only A_m s_m<66.15, and replaced DFS pruning with
   G(C)=max_omega [C Ahat(omega)-Slog(omega)], removing the circularity.
4. Missing 1.78 t^{1/3} term in the psi-theta upper bound: the pi lower bound could be overestimated.
   -> Replaced with asymmetric theta bounds, with integral coefficient 1.04 covering the cbrt term as well.
   Simpson intervals split at eps discontinuities, final interval with 10000+1e-11 relative margin.

## Final adversarial verification

Verdict: no fatal errors, under the assumption that the 136 exact computations are correct.
The interval condition, omega<=18, DFS pruning, t upper bound, and the ranges and coefficients of the Axler·eps·psi-theta citations were all checked.
Minor point: the direct sieve pi array was too small (maximum sigma 833,280 > array size 600,010), so
the description of the hit list for n<=200000 could be overstated -> fixed the array to 1,000,000 and reran; results identical.

## Independent recheck

- Python sieve brute force for n<=2,000,000: the only solutions are 3,9,34,190,224,606,680,4128,6996,8928.
- Python count of rough numbers <=100,000: 12,146 = the C++ generation count.
- phi/sigma for a sample of 25 survivors recomputed with sympy and agreed.
- All 136 exact computations have hit=0; the closest case is pi(sigma)-phi(n)=8 (n=19870583040).

## Remaining limitations

- Novelty is at the level of "no proof found." The full OEIS edit history and internal searches of arXiv/Zenodo/SSRN/Palomar
  are gaps (novelty.md).
- Proof level is paper proof + C++ computational certificate. No Lean formalization.
- Floating-point pruning depends on the EPS=1e-9 margin (accumulated error estimated at the 1e-11 level; not interval-arithmetic certified).
