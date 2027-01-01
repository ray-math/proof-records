# Liang–Wu path-isolation conjecture fails at k = 24

Hoechang Ray Kim, 2027-01-02.

For a graph $G$, the $P_k$-isolation number $\iota(G,P_k)$ is the minimum
size of a set $S\subseteq V(G)$ such that $G-N[S]$ contains no path on
$k$ vertices. Liang and Wu proved that every connected graph $G$ with
$m$ edges, $G\not\cong C_{k+3}$, satisfies $\iota(G,P_k)\le 2m/(k+4)$ for
$k\in\{5,6,7\}$ and conjectured the same bound for every $k\ge 8$.
The case $k=8$ was settled by Shreif (arXiv:2612.48394),
counterexamples for $k\ge 26$ were reported in December 2026, and
$k=25$ was refuted in the companion record
[`liang-wu-k25`](../liang-wu-k25/README.md).

**Result.** The conjecture also fails at $k=24$. Let $G$ be obtained
from the generalized Petersen graph $\mathrm{GP}(7,2)$ (14 vertices,
21 edges) by subdividing its edges non-uniformly: the two inner edges
$v_0v_2$ and $v_1v_6$ become paths of length $6$, and the other
$19$ edges become paths of length $3$. Then $G$ is connected,
$|V(G)|=62$, $|E(G)|=69$, $G\not\cong C_{27}$, and
$\iota(G,P_{24})=5 > 138/28 = 2\cdot 69/28$.

The verification is an exhaustive computational certificate:
`certificate.py` rebuilds $G$ from the description above and checks
all $\binom{62}{4}=557{,}845$ sets $S$ of size $4$, confirming that
$G-N[S]$ always contains a $P_{24}$, and exhibits a $5$-set that
isolates $P_{24}$. No human-readable reduction is claimed; an
independent explicit-path certificate for every $4$-set was also
generated and checked during the search. The example is tight in the
sense that shortening either length-$6$ edge to length $5$ creates
isolating $4$-sets.

**Novelty.** As of 2027-01-01, no proof or counterexample for
$9\le k\le 24$ was found in arXiv, Zenodo, Left to Solve, isitsolved,
or web searches by the exact statement, the bound $2m/28$, and the
construction ($\mathrm{GP}(7,2)$ subdivision). Novelty is stated at
the level "no prior result found", not as a priority claim over
unindexed records. With $k=24$ refuted, the remaining open range is
$9\le k\le 23$.

**Verification.** Exhaustive computational certificate
(`certificate.py`, deterministic, no randomness; runs in seconds).
No Lean formalization.
