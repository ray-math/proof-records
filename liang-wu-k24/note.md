# The Liang–Wu path-isolation conjecture fails at k = 24

Hoechang Ray Kim, 2027-01-02.

## Statement

Let $P_k$ denote the path on $k$ vertices. The $P_k$-isolation number
$\iota(G,P_k)$ of a graph $G$ is the minimum cardinality of a set
$S\subseteq V(G)$ such that $G-N[S]$ contains no subgraph isomorphic
to $P_k$, where $N[S]$ is the closed neighbourhood of $S$.

Liang and Wu (*$P_k$-isolation of graphs*, Taiwanese J. Math. 30(5),
2026) proved that for $k\in\{6,7\}$, every connected graph $G$ with
$m$ edges other than $C_{k+3}$ satisfies
$\iota(G,P_k)\le \frac{2m}{k+4}$, with a similar bound for $k=5$, and
conjectured the same bound for every integer $k\ge 8$. The case
$k=8$ was proved by Shreif (arXiv:2612.48394, 2026-12-30).
Counterexamples for every $k\ge 26$ were reported in December 2026,
and $k=25$ was refuted by the twice-subdivided $\mathrm{GP}(8,3)$
(see the companion record `liang-wu-k25`).

**Theorem.** The conjectured bound fails at $k=24$: there is a
connected graph $G\not\cong C_{27}$ with $m=69$ edges and
$\iota(G,P_{24})=5>\frac{138}{28}=\frac{2m}{28}$.

## Construction

Let $H=\mathrm{GP}(7,2)$ be the generalized Petersen graph with
vertices $u_0,\dots,u_6,v_0,\dots,v_6$ and edges $u_iu_{i+1}$,
$v_iv_{i+2}$, $u_iv_i$ (indices mod $7$). Thus $H$ is $3$-regular on
$14$ vertices with $21$ edges and girth $5$.

Let $G$ be obtained from $H$ by subdividing edges non-uniformly:

- the inner edges $v_0v_2$ and $v_1v_6$ are replaced by paths of
  length $6$ (five subdivision vertices each);
- each of the other $19$ edges is replaced by a path of length $3$
  (two subdivision vertices).

Then $G$ is connected,
$|V(G)|=14+19\cdot2+2\cdot5=62$, and $|E(G)|=19\cdot3+2\cdot6=69$.
Since $G$ has vertices of degree $3$, $G\not\cong C_{27}$.

## Proof

The proof is an exhaustive computational certificate
(`certificate.py`), which rebuilds $G$ exactly as described above
and verifies:

1. $G$ is connected, $|V(G)|=62$, $|E(G)|=69$;
2. for every one of the $\binom{62}{4}=557{,}845$ sets
   $S\subseteq V(G)$ with $|S|=4$, the graph $G-N[S]$ contains a
   path on $24$ vertices (checked by depth-first search), so no
   $4$-set isolates $P_{24}$ and $\iota(G,P_{24})\ge5$;
3. the $5$-set $S=\{6,11,20,33,56\}$ (in the labelling of
   `certificate.py`) does isolate $P_{24}$, so
   $\iota(G,P_{24})=5$.

Hence $\iota(G,P_{24})=5>\frac{138}{28}=\frac{2|E(G)|}{28}$, and the
conjectured bound fails at $k=24$. ∎

During the search, an independent certificate listing an explicit
$P_{24}$ in $G-N[S]$ for every $4$-set $S$ was also generated and
verified by a separate checker that rebuilds the graph from the
description; the self-contained exhaustive check in `certificate.py`
reproduces the conclusion without that file.

## Remarks

- **How the example was found.** With the base graph fixed, the
  subdivision lengths were optimized by simulated annealing, using
  the number of isolating $4$-sets as the objective. The key
  structural feature is the non-uniformity: concentrating length on
  two edges beats a balanced allocation, because subdivision
  vertices on a long edge are weak isolators (they delete no branch
  vertex) while a path using a long edge gains many vertices.
  Uniform subdivisions of the same base, and shortening the
  $k=25$ example, both fail.
- **Tightness.** $809$ of the $4$-sets leave longest path exactly
  $24$. Shortening either length-$6$ edge to length $5$ (so
  $m=68$) creates $160$ isolating $4$-sets, and the same graph does
  not refute $k=25$.
- With $k=24$ refuted, the values not settled by the results cited
  above are $9\le k\le23$ (novelty check dated 2027-01-01; see
  README). Searches of the same type did not produce a
  counterexample at $k=23$: on $\mathrm{GP}(7,2)$ with total length
  $67$ the number of isolating $4$-sets could not be reduced below
  $12$.

## References

- Y. Liang, B. Wu, *$P_k$-isolation of graphs*, Taiwanese J. Math.
  30(5) (2026), 895–912. DOI: 10.11650/tjm/260504.
- M. Shreif, *$P_8$-isolation of connected graphs*,
  arXiv:2612.48394 (2026).
