# Squarefree solutions of σ(n) = 2φ(n) with four prime factors

Author: Hoechang Ray Kim. Date: 2026-12-30.

**Result.** The squarefree n with exactly four distinct prime factors and
σ(n) = 2φ(n) are exactly 24871, 29029, 50065, 58435, 64285, 87685, 137885,
140335. Non-squarefree ω(n)=4 solutions are not classified here.

**Novelty.** "Not found" level: Broughan–Delbourgo (2013) classified
ω(n) ≤ 3 and Broughan–Zhou (2014) gave a generation heuristic with the
example 24871; no record stating this explicit complete list was found.
See novelty.md for places checked and remaining gaps. No priority claim.

**Verification.** Paper proof (finite reduction by monotone inequalities,
11 triples, exact rational p4 values) plus verify.py exact-arithmetic
recomputation and independent sieve brute force to 300000. Adversarial
review passed (verify.md). No Lean formalization.
