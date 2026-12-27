# Two results on deleting vertices from triangle-free graphs

**Hoechang Ray Kim** · Companion note to [*Sharp matching bounds for completions of triangle-free graphs*](sharp-matching.pdf), v1 · 27 December 2026

How many vertices must we remove so that the remaining vertices split into two independent sets with **all possible edges** between them? Write $b(G)$ for the fewest such deletions. The remaining graph is induced, and one side may be empty. Write $e(G)$ for the number of edges.

The first result translates an edge count into a deletion guarantee. The second describes all deletion counts that can occur at the same optimal score.

## 1. A sharp bound from the number of missing edges

Suppose $G$ is triangle-free, has $n\ge 50$ vertices and needs at least five colors. Let $D$ be the difference between the maximum possible number of edges in this class and $e(G)$. Then

$$
b(G)\le 11+D.
$$

For each integer $D\ge0$, equality is possible at every order $n\ge\max(50,49+2D)$. In particular, at $n=60$ a graph two edges below the maximum always contains an induced complete bipartite graph on at least 47 vertices, and 47 is best possible.

### Upper bound

Put $p=\lfloor(n-6)/2\rfloor$ and $q=\lceil(n-6)/2\rceil$. The [five-color edge threshold for Erdős problem 1011](https://github.com/prabhavag/erdos-1011-five-colour/blob/main/Solution.lean#L9-L14) gives the maximum $pq+5$. Section 9 of the [preprint](sharp-matching.pdf) gives the maximum $pq+16$ for the score $e+b$. Subtracting $e(G)=pq+5-D$ proves the bound. Here $D$ measures the loss in edges alone.

### Why equality is possible

Start with a cycle on five vertices. Apply the Mycielski construction twice. Each application keeps the old graph, adds an independent set of copies with the original vertices' old neighborhoods, then adds a root adjacent to all the copies. It preserves triangle-freeness and raises the chromatic number by one (preprint, §3).

Let $z$ be the first root. Put the five cycle vertices and $z$ in $Z$. The second round gives two independent sets outside $Z$.

- $A$ consists of the eleven copies made in the second round. Write $u$ for the copy of $z$.
- $B$ consists of the five copies made in the first round and the second root $v$.

The resulting graph has 23 vertices and 71 edges. The neighbors of $u$ are exactly $B$, and those of $v$ are exactly $A$. Replace $u$ and $v$ by independent sets $U,V$ of identical copies, of sizes $p-10$ and $q-5$, respectively. This makes the two sides have sizes $p,q$. Every duplication increases the edge count by the increase in the product of the side sizes. The count is therefore $pq+(71-11\cdot6)=pq+5$.

Remove $D$ disjoint edges between $U$ and $V$. Since $|U|\ge11+D$ and $|V|\ge16+D$, an untouched representative of each survives, so the original five-chromatic graph occurs as an induced subgraph. The new graph remains triangle-free.

Suppose at most $10+D$ vertices are deleted. At least one vertex of $U$ and at least six of $V$ remain. Each vertex is missing at most one neighbor on the opposite side. Some edge between the two sets survives, so the surviving members of these two independent sets must lie on opposite sides of any complete bipartite remainder. The following deletions would all be necessary.

1. All six vertices of $Z$ see neither endpoint of that surviving edge.
2. The five second-round copies of the first-round copies and the five first-round copies themselves must lie on opposite sides whenever retained, by their adjacencies to $V$ and $U$. There are no edges between the two groups. One entire group must go.
3. Each of the $D$ removed edges requires a deleted endpoint.

The three costs are disjoint. They add up to $11+D$, a contradiction. This construction uses the first model in §10 of the preprint, up to exchanging the sides.

## 2. No gaps among optimal deletion counts

Fix $k\ge3$. Among triangle-free graphs on $n$ vertices that need at least $k$ colors, maximize $h=e+b$. Let $I_n$ be the set of values of $b$ attained by maximizers.

**For all sufficiently large $n$, there is an integer interval**

$$
I_n=\{\ell,\ell+1,\ldots,u_n\},\qquad u_{n+2}=u_n+1,
$$

where $\ell$ depends only on $k$. The argument gives no numerical starting order.

### Adding vertices

Write $T(m)=\lfloor m^2/4\rfloor$. By §3 of the preprint, for large $n$ the maximum is $T(n-s)+c$ and the smallest optimal deletion count is a constant $\ell$. Each maximizer has a largest induced bipartite subgraph with independent sides $X,Y$ and $s$ remaining vertices $Z$. The sides are balanced, since the proof bounds $h$ by $|X||Y|+c$. Here $s,c$ depend only on $k$.

Given a maximizer with $b=z$, add two nonadjacent vertices, one joined precisely to $Y$ and the other precisely to $X$. This preserves triangle-freeness and leaves the old graph induced. A complete bipartite remainder containing both new vertices must be independent because they have no common neighbor. It has at most $s+2$ vertices. Any other remainder has at most $n-z+1$ vertices. For large $n$, the latter bound dominates since $n-z\ge\max(|X|,|Y|)$. Thus $b$ increases by at least one. The edge count rises by $n-s$, while the maximum score rises by exactly $n-s+1$. Hence the new graph is optimal and its deletion count is $z+1$.

Consequently $2u_n-n$ is nondecreasing on each parity and bounded above by $s$. Being integer-valued, it eventually stabilizes on each parity. This gives the claimed recurrence. For any fixed $j\ge0$, applying the same extension $j$ times starting at order $n-2j$ realizes $\ell+j$ for every sufficiently large $n$.

### Adding edges

Call a graph saturated if every further edge would create a triangle. We first show that all saturated maximizers have $b\le J$ for a constant $J$ depending only on $k$.

In the proof of the local bound in §3, the subsets $P\subseteq X$ and $Q\subseteq Y$ each have size at most $a=s2^s$. If $M$ counts missing pairs between $X\setminus P$ and $Y\setminus Q$, that proof gives

$$
e\le T(n-s)-M+2as+\binom{s}{2}.
$$

In a saturated graph every such pair has a common neighbor in $Z$. For each vertex of $Z$, its two sets of neighbors in these reduced sides have product of sizes at most $M$ by triangle-freeness. Delete the smaller set for each vertex, then delete $Z,P,Q$. This covers every missing pair and gives $b\le s+2a+s\sqrt M$. Since $e+b=T(n-s)+c$, the quantity $M-s\sqrt M$ is bounded above in terms of $k$. Thus $M$ and $b$ are bounded.

Start at $u_n$ and add legal edges one at a time until saturation. Adding one edge lowers $b$ by at most one, since deleting an endpoint in addition to an optimal deletion set restores agreement with the old graph. Optimality forces $b$ to drop by exactly one at each step. This gives every value between $J$ and $u_n$ for large $n$. The finitely many lower values from $\ell$ through $J$ follow from the two-vertex extension. This proves the interval assertion.

## Verification and credit

The Lean 4.37.1 declarations **ProofLab.Claims.biclique_five_fifty** and **ProofLab.Claims.biclique_unit_structure** cover the five-color score theorem and the interval statement, respectively. The sharpness construction for every edge deficit above is a mathematical argument in this note. The local axiom check for both declarations reported only propext, Classical.choice and Quot.sound. This note does not distribute the Lean development.

See the [preprint](sharp-matching.pdf) for the underlying lemmas, the five-color models and prior work. OpenAI Codex assisted with the research, verification and writing. This note has not undergone external peer review. No claim of priority is made.

© 2026 Hoechang Ray Kim · [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/)
