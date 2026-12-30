# Squarefree solutions of σ(n) = a·φ(n) with four prime factors, a ≥ 3

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** The squarefree n with exactly four distinct prime factors and
σ(n) = a·φ(n) for an integer a ≥ 3 are exactly 20 in number: a ranges over
3–12 with a = 11 empty, and the prime quadruples are listed in proof.md
(e.g. a=12: 2·3·5·7=210; a=3: 10659, 12441, 24969). The case a=2 is in the
sigma2phi folder; non-squarefree ω(n)=4 solutions are not classified here.

**Novelty.** "Not found" level: Broughan–Delbourgo (2013) classified
ω(n) ≤ 3 for a=2 and gave only a count bound for squarefree ω(n)=k;
Broughan–Zhou (2014) covered at most three prime factors. OEIS A068390,
A104900, A104901, A074891 originals were read directly and state no such
list. See novelty.md for places checked and remaining gaps. No priority
claim.

**Verification.** Paper proof (monotone finite recursion, last prime forced
by p4=(R+1)/(R−1)) plus verify.py exact-rational recomputation and
independent sieve brute force to 300000. Adversarial review: see verify.md.
No Lean formalization.
