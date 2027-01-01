# The Liang–Wu path-isolation conjecture fails at k = 25

Hoechang Ray Kim, 2027-01-01.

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
Counterexamples for every $k\ge 26$ were reported in December 2026:
a $3$-regular graph of girth at least $k$ satisfies
$\iota(G,P_k)>m/15\ge 2m/(k+4)$.

**Theorem.** The conjectured bound fails at $k=25$: there is a
connected graph $G\not\cong C_{28}$ with $m=72$ edges and
$\iota(G,P_{25})\ge 5>\frac{144}{29}=\frac{2m}{29}$.

## Construction

Let $H=\mathrm{GP}(8,3)$ be the generalized Petersen graph with
vertices $u_0,\dots,u_7,v_0,\dots,v_7$ and edges
$u_iu_{i+1}$, $v_iv_{i+3}$, $u_iv_i$ (indices mod $8$). Thus $H$ is
$3$-regular on $16$ vertices with $24$ edges (the Möbius–Kantor
graph). Let $G$ be obtained from $H$ by subdividing every edge twice,
so every edge of $H$ becomes a path of length $3$ in $G$. Then $G$ is
connected, $|V(G)|=16+2\cdot24=64$, and $|E(G)|=3\cdot24=72$.

Call the original vertices of $H$ the *branch vertices* of $G$; the
other $48$ vertices are *subdivision vertices*, each adjacent to
exactly one branch vertex.

## Proof

Suppose $S\subseteq V(G)$ with $|S|=4$. We show $G-N[S]$ contains a
$P_{25}$, so $\iota(G,P_{25})\ge5$.

Let $B$ be the set of branch vertices and put $D=B\cap N[S]$.

*Claim 1.* $|D|\le4$.

Indeed, the closed neighbourhood of any single vertex of $G$ contains
at most one branch vertex: if $s\in B$, its neighbours are subdivision
vertices; if $s$ is a subdivision vertex on the subdivided edge
$b\!-\!x\!-\!y\!-\!b'$ with $s=x$, then $N[s]=\{b,x,y\}$ contains the
single branch vertex $b$, and similarly for $s=y$. Hence each of the
four vertices of $S$ accounts for at most one vertex of $D$.

*Claim 2.* If $bb'$ is an edge of $H$ with $b,b'\notin D$, then the
whole subdivided path $b\!-\!x\!-\!y\!-\!b'$ lies in $G-N[S]$.

For if, say, $x\in N[S]$, then some $s\in S$ lies in
$N[x]=\{b,x,y\}$. If $s=b$ or $s=x$ then $b\in N[S]$, i.e. $b\in D$;
if $s=y$ then $b'\in N[y]\subseteq N[S]$, i.e. $b'\in D$. Both
contradict the assumption. The same argument applies to $y$, and
$b,b'\notin N[S]$ by definition of $D$.

By Claim 2, $G-N[S]$ contains the graph obtained from $H-D$ by
subdividing every edge twice. By Claim 1, $|D|\le4$.

*Lemma.* Deleting any at most $4$ vertices from $\mathrm{GP}(8,3)$
leaves a path on $9$ vertices.

The lemma is a finite check over $\sum_{r=0}^{4}\binom{16}{r}=2517$
deletion sets; `certificate.py` verifies it exhaustively (the minimum
over all cases of the longest path order in $H-D$ is exactly $9$).

A $P_9$ in $H-D$ subdivides to a path in $G-N[S]$ with
$9+2\cdot8=25$ vertices. Hence no $4$-set isolates $P_{25}$ in $G$,
$\iota(G,P_{25})\ge5>144/29=2|E(G)|/29$, and the conjectured bound
fails at $k=25$. ∎

## Remarks

- The same exhaustive check over all $\binom{64}{4}$ sets $S$ in $G$
  (a separate computation, not part of the proof above) shows
  $G-N[S]$ always contains a $P_{27}$, so this graph also refutes
  $k=26$ and $k=27$. Shortening any single subdivided edge from
  length $3$ to length $2$ creates an isolating $4$-set for $P_{25}$,
  so the example is tight in that sense.
- With $k=25$ refuted, the values not settled by the results cited
  above are $9\le k\le24$ (novelty check dated 2027-01-01; see
  README).

## References

- Y. Liang, B. Wu, *$P_k$-isolation of graphs*, Taiwanese J. Math.
  30(5) (2026), 895–912. DOI: 10.11650/tjm/260504.
- M. Shreif, *$P_8$-isolation of connected graphs*,
  arXiv:2612.48394 (2026).
