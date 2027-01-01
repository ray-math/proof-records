# Liang–Wu path-isolation conjecture fails at k = 25

Hoechang Ray Kim, 2027-01-01.

For a graph $G$, the $P_k$-isolation number $\iota(G,P_k)$ is the minimum
size of a set $S\subseteq V(G)$ such that $G-N[S]$ contains no path on
$k$ vertices. Liang and Wu proved that every connected graph $G$ with
$m$ edges, $G\not\cong C_{k+3}$, satisfies $\iota(G,P_k)\le 2m/(k+4)$ for
$k\in\{5,6,7\}$ and conjectured the same bound for every $k\ge 8$.
The case $k=8$ was settled by Shreif (arXiv:2612.48394), and
counterexamples for $k\ge 26$ were reported in December 2026
(high-girth cubic graphs with $\iota(G,P_k)>m/15$).

**Result.** The conjecture also fails at $k=25$. Let $G$ be obtained
from the generalized Petersen graph $\mathrm{GP}(8,3)$ (16 vertices,
24 edges) by subdividing every edge twice. Then $G$ is connected,
$|V(G)|=64$, $|E(G)|=72$, $G\not\cong C_{28}$, and
$\iota(G,P_{25})\ge 5 > 144/29 = 2\cdot 72/29$.
An exhaustive check over all $\binom{64}{4}$ sets $S$ (not needed for
the proof) shows $G-N[S]$ always contains a $P_{27}$, so the same
graph also refutes $k=26$ and $k=27$, independently of the high-girth
constructions.

The proof is a hand reduction to a finite check on $\mathrm{GP}(8,3)$:
deleting any at most $4$ vertices of $\mathrm{GP}(8,3)$ leaves a path
on $9$ vertices. That lemma is verified by exhaustive computation
(2,517 cases) in `certificate.py`.

**Novelty.** As of 2027-01-01, no proof or counterexample for
$9\le k\le 25$ was found in arXiv, Zenodo, Left to Solve, isitsolved,
or web searches by the exact statement, the bound $2m/29$, and the
construction ($\mathrm{GP}(8,3)$ subdivision / Möbius–Kantor graph).
Novelty is stated at the level "no prior result found", not as a
priority claim over unindexed records. The remaining open range is
$9\le k\le 24$.

**Verification.** Paper reduction plus computational certificate
(`certificate.py`, exhaustive, no randomness). No Lean formalization.
