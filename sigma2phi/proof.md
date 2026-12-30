# Squarefree solutions of σ(n) = 2φ(n) with four prime factors

Author: Hoechang Ray Kim. Date: 2026-12-30.

## Theorem

If n is squarefree, has exactly four distinct prime factors, and satisfies
σ(n) = 2φ(n), then n is one of

24871, 29029, 50065, 58435, 64285, 87685, 137885, 140335.

This is not a classification of all ω(n)=4 solutions: non-squarefree
solutions are outside the scope. Broughan–Delbourgo (2013) classified the
solutions with ω(n) ≤ 3 (namely 3, 35, 1045, exponents allowed);
Broughan–Zhou (2014) gave a heuristic generation procedure for squarefree
solutions and the example 24871. The present note is the explicit complete
list in the squarefree ω(n)=4 case.

## Proof

Write n = p1 p2 p3 p4 with p1 < p2 < p3 < p4 primes. Since n is squarefree,
σ(n)/φ(n) = ∏ (pi+1)/(pi−1), so

∏_{i=1}^4 (pi+1)/(pi−1) = 2.   (1)

The factor (p+1)/(p−1) is decreasing in p.

p1 ≠ 2 (factor 3 > 2) and p1 ≠ 3 (factor 2, remaining factors > 1).
If p1 ≥ 11 then the product is at most the value at (11,13,17,19),
which is (12/10)(14/12)(18/16)(20/18) = 1.75 < 2. Hence p1 ∈ {5,7}.

Case p1 = 7. The remaining three factors multiply to 3/2. If p2 ≥ 13 the
product is at most the value at (13,17,19), namely
(14/12)(18/16)(20/18) < 1.46 < 3/2, so p2 = 11 and the last two factors
multiply to 5/4. If p3 ≥ 19 their product is at most
(20/18)(22/20) < 1.23 < 5/4 (the second factor uses p4 ≥ p3+2 ≥ 21, an upper bound, not a prime factor), so p3 ∈ {13,17}.

Case p1 = 5. The remaining three factors multiply to 4/3. p2 ≠ 7, since
(8/6) = 4/3 and the other factors exceed 1. If p2 ≥ 19 the product is at
most the value at (19,23,29), namely (20/18)(24/22)(30/28) < 1.30 < 4/3
(any larger p2 forces larger p3, p4 and a smaller product). Hence
p2 ∈ {11,13,17}.

Now fix (p1,p2). The product of the first three factors is < 2, and since
p4 ≥ p3+2 (distinct odd primes) and (p+1)/(p−1) is decreasing,

2 ≤ (∏_{i=1}^3 (pi+1)/(pi−1)) · (p3+3)/(p3+1).   (2)

Both conditions are monotone in p3, so each pair leaves only finitely many
p3, checked directly:

- (5,11): p3 ∈ {23,29,31,37}
- (5,13): p3 ∈ {17,19,23,29}
- (5,17): p3 ∈ {19}
- (7,11): p3 ∈ {13,17}

(For instance, for (5,11) the first two factors give 9/5; condition (2)
fails for p3 ≥ 41 since (9/5)(42/40)(44/42) < 2, and the product of three
factors is ≥ 2 for p3 ≤ 19 since (9/5)(20/18) = 2. The other pairs are
identical short checks; verify.py recomputes them in exact arithmetic.)

For each triple, (1) determines t = (p4+1)/(p4−1), hence
p4 = (t+1)/(t−1), a single rational number:

| triple | p4 | verdict |
|---|---|---|
| (5,11,23) | 109 | prime, n = 137885 |
| (5,11,29) | 55 | not prime |
| (5,11,31) | 49 | not prime |
| (5,11,37) | 39 | not prime |
| (5,13,17) | 127 | prime, n = 140335 |
| (5,13,19) | 71 | prime, n = 87685 |
| (5,13,23) | 43 | prime, n = 64285 |
| (5,13,29) | 31 | prime, n = 58435 |
| (5,17,19) | 31 | prime, n = 50065 |
| (7,11,13) | 29 | prime, n = 29029 |
| (7,11,17) | 19 | prime, n = 24871 |

Each surviving n indeed satisfies σ(n) = 2φ(n) by construction. ∎

## Verification

verify.py (exact rational arithmetic) recomputes the triple list from the
two inequalities without assuming it, evaluates p4 for each triple, and
independently brute-forces all squarefree ω(n)=4 solutions up to 300000
by sieve; both give the same eight numbers. The script searches a finite box and a finite range; completeness rests on the inequalities in the proof, not on the brute force.
