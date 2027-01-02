# The Liang–Wu $P_9$-isolation bound $\iota(G,P_9)\le 2m/13$

Hoechang Ray Kim, 2027-01-02.

**Theorem.** Let $G$ be a connected graph with $m$ edges,
$G\not\cong C_{12}$. Then $\iota(G,P_9)\le 2m/13$, where
$\iota(G,P_9)$ is the minimum size of a set $S\subseteq V(G)$ such that
$G-N[S]$ contains no path on $9$ vertices.

This is the case $k=9$ of the Liang–Wu conjecture
$\iota(G,P_k)\le 2m/(k+4)$ ($G\not\cong C_{k+3}$), proved by Liang–Wu
for $k\in\{5,6,7\}$ and by Shreif for $k=8$ (arXiv:2612.48394).
The proof below is a paper argument with several finite steps discharged
by exhaustive computation; §10 lists every computational certificate,
its scope, and how to run it. There is no Lean formalization.
Novelty is claimed only at the level "no prior proof or counterexample
for $k=9$ found" as of 2027-01-02 (arXiv, Zenodo, Left to Solve,
isitsolved, and web searches by the exact statement and the bound
$2m/13$; the Left to Solve entry page itself could not be located, so
that check is search-level).

## 1. Notation and the simultaneous induction

Write $\iota(G)=\iota(G,P_9)$. For a vertex $v$, $r(v)$ is the number of
edges incident with $N[v]$ (the edges deleted with $N[v]$), and $h(v)$
is the number of components of $G-N[v]$ isomorphic to $C_{12}$;
$u(v)=r(v)-h(v)$. Note $\iota(C_{12})=2=\lfloor 24/13\rfloor+1$: the
exceptional cycle exceeds the floor bound by exactly the amount the
conjecture's constant is designed to absorb.

We prove two statements by simultaneous induction on $m$:

- $T(m)$: every connected graph with $m$ edges, $\not\cong C_{12}$,
  satisfies $\iota\le\lfloor 2m/13\rfloor$ (equivalent to the theorem).
- $Q(m)$: there is no connected graph with $m=13t$, $t\ge2$, and
  $\iota=2t$ ("tight"), and none with $m=13a+7$, $a\ge1$, and
  $\iota=2a+1$.

A connected graph with $\iota=\lfloor 2m/13\rfloor$ is called
*floor-tight*, and $E_r$ denotes a floor-tight graph with
$m\equiv r\pmod{13}$; thus tight $=E_0$, and $Q(m)$ excludes $E_0$
($t\ge2$) and $E_7$ ($a\ge1$). For any graph $H$ put
$s'(H)=2m(H)-13\iota(H)+2[H\cong C_{12}]\ge0$ under $T(<m)$ applied to
components; $s'=0$ for $C_{12}$, for tight graphs, and for $m=0$;
$s'=1$ exactly for $E_7$ graphs; $s'=2$ exactly for $E_1$ graphs
($m=13b+1$, $\iota=2b$, including a single edge, $b=0$). No component
with $s'=1$ and $m=7$ exists, since $P_9$ needs $8$ edges; so an
$s'=1$ component smaller than the ambient graph contradicts $Q(<m)$.

The induction step splits as follows. If $m\not\equiv6\pmod{13}$,
$T(m)$ is proved in §3 without $Q$. If $m\equiv6\pmod{13}$, $T(m)$
follows from $Q(<m)$ by the attachment argument of §4. So the content
is $Q(m)$ (§5–§9): a tight graph decomposes into a smaller $E_7$
component, and an $E_7$ graph is reduced to one remaining
configuration, which is then excluded by a cascade/charging argument.

Three elementary claims are used throughout, in the form adapted from
Shreif's $k=8$ proof. In a tight ($t\ge2$) or $E_7$ ($a\ge1$) graph:

- **Claim 2.** No vertex has two leaf neighbours. (Deleting one leaf
  does not decrease $\iota$: a $P_9$ using it can use the other leaf
  instead. But $m$ drops by $1$, contradicting $T(m-1)$.)
- **Claim 3.** No triangle has two vertices of degree $2$. (For such a
  triangle $uab$, deleting the edge $ua$ does not decrease $\iota$: a
  $P_9$ using $ua$ can be rerouted through $b$. Again $T(m-1)$ is
  contradicted. Note the edge to delete is $ua$, not $ab$.)
- **Claim 1.** A pendant $C_{12}$ (a $C_{12}$ subgraph whose removal
  leaves a connected graph) has at least $3$ boundary edges. For $2$
  boundary edges, choose the two attachment points (or one attachment
  point and its antipode if they coincide) inside the $C_{12}$; for $1$,
  choose the attachment point and its antipode; in both cases the
  $C_{12}$ is isolated, the boundary is cut, and the cost together with
  $T(<m)$ on the remainder is below the extremal value, using $Q(<m)$
  when the remainder would itself be tight or $E_7$. The two small
  exceptions (tight $m=26$ with remainder $C_{12}$, or with remainder
  tight of $m=13$) are checked by explicit choices of $3$ vertices.

Consequently every $C_{12}$ component of $G-N[v]$ has $\ge3$ boundary
edges. Slack accounting at a vertex $v$ of a tight or $E_7$ graph $G$,
with $\Sigma=\sum s'(H_i)$ over the components $H_i$ of $G-N[v]$, gives
$\iota(G)\le1+\sum\iota(H_i)$, hence

$$\Sigma\le13-2u(v)\ \text{(tight)},\qquad
  \Sigma\le14-2u(v)\ \text{($E_7$)},$$

with $\Sigma\equiv-2u(v)$, resp. $\Sigma\equiv14-2u(v)\pmod{13}$.
In particular $u(v)\le6$ (tight) and $u(v)\le7$ ($E_7$) for every $v$,
and the extremal values force $\Sigma$ exactly: tight $u=6$ gives
$\Sigma=1$; $E_7$ $u=7$ gives $\Sigma=0$; $E_7$ $u=6$ gives $\Sigma=2$.
Writing $d=\deg v$, $e$ for the edges inside $N(v)$, $B$ for the
boundary edges from $N[v]$, $p=h(v)$, $q$ for the number of nontrivial
non-$C_{12}$ components and $z$ for the number of isolated-vertex
components, Claim 1 gives $B\ge3p+q+z$ and

$$u(v)\ge d+e+2p+q+z.\tag{*}$$

## 2. Saving lemma, tight graphs with $m=13$, attachment facts

**Saving Lemma.** Assume $T(<m_H)$. Let $H$ be connected,
$m_H=13b+r_0$, $\iota(H)=\lfloor2m_H/13\rfloor=:t\ge1$. If
$r_0\in\{0,7,8\}$ then $\iota(H-N[x])\le t-1$ for every $x\in H$. If
$r_0=1$, $b\ge1$, the same holds except for one graph: $H$ is $C_{12}$
with a pendant path of length $2$ ($b=1$) and $x$ is its end leaf,
where $\iota(H-N[x])=2$.

*Proof.* Suppose $\iota(H-N[x])\ge t$. Apply $T(<m_H)$ to the
components $H_i$ of $H-N[x]$, of which $p$ are $C_{12}$'s. With
$s=2m_H\bmod13$ and $s_i=2m(H_i)\bmod13$ one gets
$\sum s_i+2r(x)\le s+13p$, and since $C_{12}$ components have
$s_i=11$, $2r(x)\le s+2p$. On the other hand each component of
$H-N[x]$ has a boundary edge to $N[x]$, so with $B$ boundary edges,
$p\le B$ and $r(x)=e(N[x])+B\ge1+p$. For $r_0=0$ ($s=0$) and $r_0=7$
($s=1$) this gives $r(x)\le p$, a contradiction. For $r_0=8$ ($s=3$)
it forces $r(x)=p+1$, $e(N[x])=1$, components exactly $p$ copies of
$C_{12}$, so $m_H=13p+1\not\equiv8\pmod{13}$, a contradiction. For
$r_0=1$ ($s=2$) it forces $r(x)=p+1$, $e(N[x])=1$, components exactly
$p=b$ copies of $C_{12}$, $x$ a leaf whose neighbour $y$ is joined by
one edge to each $C_{12}$; choosing $y$ and the antipode of each
attachment point isolates $H$ with $b+1$ vertices, so $2b\le b+1$,
$b\le1$, and $b=1$ is the stated exception. ∎

The same computation gives saving for $E_9$ graphs with no exception,
and for $E_2$ graphs ($m=13c+2$, $\iota=2c$) failure at $x$ only in
explicit small configurations with $c\le2$ (a leaf attached to a hub
joined to $C_{12}$'s and at most one tight $m=13$ piece, or a
degree-$2$ centre whose neighbours carry $C_{12}$'s); both are used
in §7. In particular a prescribed point of an $E_1/E_8/E_9$ piece can
be covered by an optimal isolating set (choose the point itself, or
the hub in the exceptional cases), and a prescribed point of a piece
with $s'\le5$ can always be so covered.

**Tight graphs with $m=13$.** A connected graph $H$ with $m=13$ and
$\iota(H)=2$ is $C_{13}$ or $C_{12}^+$ ($C_{12}$ with one leaf).
Indeed $r(v)\ge6$ would give $\iota\le1$, so $r\le5$ everywhere;
$\Delta\ge4$ contradicts Claims 2–3; a degree-$3$ vertex has neighbour
degrees $(1,2,2)$ (type A, $r=5$), the triangle type $(3,2,1)$ being
excluded since it saturates a $5$-vertex component or creates an
$r=6$ neighbour. Hence $T=H-L$ ($L$ the leaves) is a path or cycle.
A path is isolated by one vertex at spacing $7$. A cycle of length
$q$ with $13-q$ leaves: $q=13,12$ give the two examples; $q\le9$ is
isolated by one vertex; $q=11$ (two leaves) and $q=10$ (three leaves)
admit a single vertex whose residual path, leaves included, has at
most $8$ vertices, by choosing it at distance $\ge3$ from the
leaf-bearing vertices, resp. avoiding the at most three choices whose
residual path ends are both leaf-bearing.

**Attachment facts.** For $H\in\{C_{13},C_{12}^+,C_{12}\}$ the
following finite facts are verified by exhaustive check
(`certificates/attach_lemma.py`, `coverage.py`, `coverage3.py`,
`coverage4.py`; all are also accessible to spacing arguments):

- (L4) every $z\in H$ lies in $N[D]$ for some isolating $D$, $|D|=2$;
- (Pair2) any two prescribed points of $H$ are covered by $N[D]$ for
  some isolating $D$, $|D|=2$;
- (L1) if $x$ is not the leaf of $C_{12}^+$, some $d$ isolates $H-x$
  (i.e. $(H-x)-N[d]$ has no $P_9$);
- (L2) for every $x$, some $d$ makes $H-N[x]-N[d]$ $P_9$-free;
- (L3) if $x$ is not the leaf, some $d$ isolates $(H-x)$ even with one
  pendant attached at any prescribed $y$; if $x$ is the leaf, choosing
  $x$ itself works with a pendant path of length $2$ at $y$ (L3b);
- (L5) if $x$ is not the leaf, some $d$ isolates $(H-x)$ with pendants
  attached at any two prescribed points;
- (Pend2) deleting a non-leaf point of $H$, the remainder with
  pendants at any two prescribed points is isolated by one vertex
  (in fact any number of pendants: choose the centre opposite $x$;
  the residual core segment has $\le5$ vertices);
- (Del2Pend) deleting two points of $H$, the remainder with one
  pendant is isolated by one vertex.


## 3. The case $m\not\equiv6\pmod{13}$: integrality trick

This adapts Shreif's $k=8$ proof. For any vertex $v$, induction on the
components of $G-N[v]$ (with the $C_{12}$ penalty) gives

$$\iota(G)\le\frac{2m}{13}+1-\frac{2}{13}\bigl(r(v)-h(v)\bigr).\tag{**}$$

If $u(v)=r(v)-h(v)\ge7$ this already contradicts a counterexample.
If $u(v)=6$ it gives $\iota\le2m/13+1/13$; since $\iota$ is an integer
and $2m\bmod13\ne12$ when $m\not\equiv6\pmod{13}$, this still gives
$\iota\le\lfloor2m/13\rfloor$. Hence in a minimal counterexample with
$m\not\equiv6\pmod{13}$, **every vertex has $u(v)\le5$** — the same
threshold as in the $k=8$ proof, where $1/\alpha=6$ is integral. The
remaining steps are Shreif's, with $k=9$ numerics:

- $\Delta\le2$ (path/cycle) is handled directly: a path by choosing
  every $11$th vertex from the $9$th; a cycle $C_n$, $n\ne12$, by
  spacing $11$, checking $t=\lceil n/11\rceil$ against $2n/13$ for
  $t=1$ ($n\ge9$), $t=2$ ($n\ge13$, using $n\ne12$), $t\ge3$
  ($n>11(t-1)$).
- Claims 1–3 hold in this setting by the same deletion arguments
  (Claim 1: boundary $2$ costs $2+2(m-14)/13=2m/13-2/13$; boundary $1$
  costs exactly $2m/13$; remainder $C_{12}$ means $m\in\{25,26\}$ and
  $\iota\le3$ by an explicit choice).
- $h(v)\ge2$ gives $u(v)\ge3+2h(v)\ge7$, impossible. $h(v)=1$ forces
  $\Delta=3$, $r(v)=6$, $m=18$, boundary distribution $(2,1,0)$ or
  $(1,1,1)$ into the $C_{12}$ (distribution $(3,0,0)$ violates
  Claim 2); in both cases two explicit vertices isolate $G$, but
  $2<36/13$, a contradiction. So $h(v)=0$ and $r(v)\le5$ for all $v$.
- Then $\Delta=3$: $\Delta=5$ is a star on $6$ vertices; $\Delta=4$
  forces three leaf neighbours, against Claim 2. A degree-$3$ vertex
  has $e_{int}+e_{out}\le2$; $e_{int}=1$ contradicts Claim 3 or
  saturates the graph on $5$ vertices (the degree-$3$ neighbour also
  has $h=0$, $r\le5$, so its third neighbour is a leaf); hence
  $e_{int}=0$ and Claim 2 forces neighbour degrees $(1,2,2)$: every
  degree-$3$ vertex is type A.
- With $L$ the leaves, $T=G-L$ is a path or cycle, and any $D$ leaving
  components of $\le6$ vertices in $T-N_T[D]$ isolates $G$ (a $P_9$
  loses at most its two end leaves). Path: spacing $7$,
  $|D|=\lfloor s/7\rfloor\le2m/13$. Cycle of length $q$: spacing $9$,
  with $q\le6$ impossible ($P_9$ absent), $7\le q\le9$ one vertex, and
  $q\ge10$ checked against $2m/13$ directly (the only tight subcase
  $m\le12$ is isolated by one leaf-bearing vertex).

This proves $T(m)$ for $m\not\equiv6\pmod{13}$, with no use of $Q$.

## 4. The case $m\equiv6\pmod{13}$, assuming $Q(<m)$

Let $m=13s+6$, $s\ge1$, and suppose $\iota(G)\ge2s+1$. Now $(**)$ only
gives $u(v)\le6$. Claims 1–3 hold as in §1. $\Delta\ge5$ is impossible
by $(*)$ and Claim 2. A degree-$4$ vertex must have $h=1$, neighbour
degrees $(1,2,2,2)$ and all $3$ boundary edges into the $C_{12}$;
the $364$ attachment multisets are checked exhaustively
(`certificates/check_fix3.cpp`) to have $\iota\le2$. So $\Delta\le3$.

If every degree-$3$ vertex is type A, $T=G-L$ is a path or cycle with
$\le1$ leaf per vertex, and spacing choices give $\iota\le2s$
(path $\lceil(m-5)/9\rceil$, cycle $\lceil m/9\rceil$, with $C_{19}$
checked by hand; cf. §5). Otherwise some vertex has $u=6$: indeed if
all $u\le5$ then every degree-$3$ vertex has $h=0$, $r\le5$ and is
type A or saturates a small component, as in §3. At a $u=6$ vertex,
slack accounting and $Q(<m)$ force the components of $G-N[v]$ to be
$h$ copies of $C_{12}$, $t=s-h$ tight pieces with $m=13$
($C_{13}$/$C_{12}^+$ by §2), and isolated vertices, with
$3-e_{int}\ge h+s+z$.

- $h\ge2$: impossible.
- $h=1$, $s=1$ or $s=2$: finite attachment patterns
  ($45{,}210$ and $106{,}920$ configurations, the latter with tight
  attachment points taken up to automorphism) all have
  $\iota\le2$, resp. $\iota\le4$ (`check_fix3.cpp`).
- $h=0$: $v$ is type B $(2,2,2)$, type C $(1,2,3)$, or triangle type
  ($e_{int}=1$: neighbour degrees $(3,3,1),(3,2,2)$; $e_{int}=2$:
  $(3,3,2)$), with $s+z\le3-e_{int}$. For type C, the degree-$3$
  neighbour $d$ has its other two neighbours of degrees $(1,2)$ in the
  standard case; degrees $(2,2)$ or $(1,3)$ make $d$ itself a $u=6$
  centre with $h(d)=1$, $s\le1$, already checked; $(2,3)$ or $(3,3)$
  contradicts $(*)$ at $d$.

It remains to isolate $G$ with $2s$ vertices in the $h=0$ case. The
idea is to choose a neighbour of $v$ instead of $v$: this deletes $v$
and one attachment point of a tight piece for free. The cases
($s\le3$ for type B, $s\le2$ for type C and triangle type, by the
boundary count) are:

- **B, $s=3$:** one boundary edge to each piece. Choose the neighbour
  $a$ towards one piece, one vertex isolating that piece minus its
  attachment point (L1), and (L4) sets of size $2$ containing the
  attachment points of the other two pieces: total $6$. If the
  attachment point is the $C_{12}^+$ leaf, choose it instead of $a$
  and use (L2).
- **B, $s=2$:** distribution $2+1$. The piece receiving two boundary
  edges is treated by (L3)/(L3b) (the other neighbour becomes a
  pendant), the other by (L4): total $4$.
- **B, $s=1$:** (L5) gives total $2$; if all three attachment points
  are the $C_{12}^+$ leaf, choose the leaf and use (L2).
- **C, $s=2$:** the two effective boundary edges go to different
  pieces (otherwise $s=1$); as in B, $s=2$, with the leaf-side piece
  handled by choosing its attachment point and (L2): total $4$.
- **C or triangle, $s=1$, and B/C/triangle distributions with
  isolated-vertex components:** finite attachment configurations
  ($4{,}758+364+1{,}508$ for $s=1$ including zero-component variants,
  $676$ for B, $s=2$ with a zero component), all with $\iota\le2s$
  (`check_fix3.cpp`).
- **Triangle, $s=2$:** one boundary edge to each piece. For types
  $(3,3,1)$ and $(3,2,2)$ choose a triangle vertex to save on one
  piece (L1) and use (L4) on the other; for $(3,3,2)$ choose the
  degree-$3$ neighbour to save on both pieces by (L1): total $3\le4$,
  with the leaf exception handled by choosing the attachment point.

Thus $T(m)$ for $m\equiv6\pmod{13}$ follows from $Q(<m)$.

## 5. $Q(m)$: reduction to one configuration

Let $G$ be tight ($m=13t$, $t\ge2$, $\iota=2t$) or $E_7$
($m=13a+7$, $a\ge1$, $\iota=2a+1$), assuming $T(<m)$, $Q(<m)$.

**All-A exclusion.** If $\Delta\le3$ and every degree-$3$ vertex is
type A, then $T=G-L$ is a path or cycle with $\le1$ leaf per vertex.
Choosing centres leaving core segments of $\le6$ vertices isolates $G$.
For a path core of $s$ vertices, $t=\lceil(s-6)/9\rceil$ centres with
offset $7$ or $8$ chosen according to $s$ (the offset matters: fixed
positions $9,18,\dots$ leave a first segment of $7$ that can carry
leaves at both ends) give $\iota\le\lceil(m-5)/9\rceil$. For a cycle
core, spacing $9$ gives $\iota\le\lceil m/9\rceil$, except $m=20$
($C_{19}$ plus a leaf, $C_{20}$) checked directly with $2$ centres.
For $m\ge20$, $m\equiv0,1,7\pmod{13}$, both bounds are
$\le\lfloor2m/13\rfloor-1$ (equality at $m=20,26,27,33$; increasing
$m$ by $13$ raises the target by $2$ and the ceiling bounds by at
most $2$). Hence tight ($t\ge2$) and $E_7$ ($a\ge1$) graphs are not
all-A. (`certificates/check_alla.cpp` verifies the constructions on
all leaf subsets at the base cases $m=20,26,27,33$; the paper argument
above covers all $m$.)

**Branch vertex.** $\Delta\ge5$ is impossible by $(*)$ and Claim 2.
If $\Delta=4$, a degree-$4$ vertex has $u\ge6$. If $\Delta=3$ and some
degree-$3$ vertex is not type A, that vertex (or, in the triangle
subcase $(3,2,1)$ with $r=5$, its degree-$3$ neighbour) has $u\ge6$:
for $e_{int}=0$ the neighbour degrees sum to $\ge6$; for
$e_{int}\ge1$ one checks $r\ge6$ outside the saturating small cases,
and $h\ge1$ is then constrained by $(*)$ to give $u\ge6$ as well.
Call such a vertex a *branch vertex*.

**Tight case ends.** At a branch vertex of a tight graph, $u=6$ and
$\Sigma=1$; but there is no $s'=1$ component (§1). Contradiction.
So no tight graph with $t\ge2$ exists, given $Q(<m)$: Lemma T is
equivalent to the non-existence of smaller $E_7$ graphs.

**$E_7$ case.** At a branch vertex, $u\in\{6,7\}$.

- $u=7$: $\Sigma=0$, so the components are $p$ copies of $C_{12}$,
  $t$ tight $m=13$ pieces and $z$ isolated vertices, $a=p+t\le4$.
  Inequality $(*)$ and the neighbour-degree sum $S=7+p+e$ leave
  finitely many types $(d,e,p,t,z)$, $d\in\{3,4\}$ — including the
  degree-$3$, $r=7$ types $(3,2,2)$, $(3,3,1)$ ($e=0$), $(3,3,2)$
  ($e=1$), $(3,3,3)$ ($e=2$) that a naive type classification misses.
  All $685{,}281$ configurations (neighbour-internal edges, boundary
  distributions with $\ge3$ edges to each $C_{12}$, attachment patterns
  up to component automorphism, labelled neighbours; filtered only by
  Claims 2–3 and $\Delta$) satisfy $\iota\le2a$
  (`certificates/check_finite.py`, modes `u7small`/`u7big`; the
  $\iota$ test branches on $N[P_9]$ for a found $P_9$, which every
  isolating set must meet).
- $u=6$, $p+t\ge1$: $\Sigma=2$, so the components are one $E_1$ piece
  $H$ ($m=13\beta+1$, $\iota=2\beta$), $p$ copies of $C_{12}$, $t$
  tight pieces, $z$ isolated vertices, $a=\beta+p+t$. Inequality $(*)$
  leaves five types, all with $d=3$:
  $(e,p,t,z)\in\{(0,0,1,0),(0,0,1,1),(0,0,2,0),(0,1,0,0),(1,0,1,0)\}$.
  If $\beta=0$ ($H$ a single edge) the whole graph is finite and
  checked exhaustively. If $\beta\ge1$ and $H$ receives two boundary
  edges (first type only), choose the neighbour towards the tight
  piece and isolate it minus its attachment point by (L1) (leaf case:
  choose the leaf, (L2)); the rest is $H$ with $\le2$ extra vertices,
  $13\beta+3$ edges, so $\iota\le2\beta$ by $T(<m)$; total $2a$.
  If $H$ receives one boundary edge at $x_H$, choose $x_H$: by the
  Saving Lemma $\iota(H-N[x_H])\le2\beta-1$ (the bad exception is
  handled by choosing the middle vertex of the pendant path instead),
  and the remaining finite gadget-plus-pieces graph has
  $\iota\le2p+2t$ by exhaustive check (modes `u6res`/`u6bad`).
  In all cases $\iota\le2a$, a contradiction. Note $h\ge1$ branch
  vertices are included here and in the $u=7$ case.

The only surviving possibility is $u=6$, $p=t=0$: **the components of
$G-N[v]$ are one $E_1$ graph $H$ ($m=13a+1$, $\iota=2a$) and isolated
vertices.** Call this the *tcnt $=0$* configuration: $G$ is an $E_7$
graph obtained from an extremal $E_1$ graph $H$ by attaching a branch
gadget ($N[v]$, plus for type C the extra leaf of the degree-$3$
neighbour) with $2$–$3$ boundary edges ("stubs") into $H$ and possibly
isolated vertices, and $\iota(G)=\iota(H)+1$ would have to hold.
Also $\Delta(G)\le3$: a degree-$4$ vertex in tcnt $=0$ position has
$e+z\le1$ and neighbour-degree sum $6+e$, contradicting Claim 2
($e=0$) or Claim 3 and the degree sum ($e=1$).


## 6. tcnt $=0$ with $a=1$: the $m=14$ enumeration

Here $H$ has $14$ edges and $\iota(H)=2$ (if $\iota(H)\le1$, choosing
$v$ gives $\iota(G)\le2$). This case is closed by computation, with
the gadget side encoded without any type classification: $v$ has
neighbours $a,b,c$, $e_{int}$ edges among them and $s=3-e_{int}$
boundary edges to $V(H)$ plus at most two isolated vertices $p_0,p_1$
($e_{int}=3$ disconnects $G$). Every actual configuration is among
the $\binom{\{a,b,c\}\times(V(H)\cup\{p_0,p_1\})}{s}$ choices.

Connected graphs $H$ with $14$ edges ($6\le|V(H)|\le15$) were
enumerated with nauty `geng -cq n 14:14`: $450{,}141$ graphs (agreeing
with OEIS A002905, $a(14)$), of which exactly $12$ have $\iota\ge2$,
all with $\iota=2$: two theta graphs (path lengths $2,2,10$ and
$1,2,11$ between the degree-$3$ vertices), $C_{12}$ with two leaves
(same vertex, or at distances $1$–$6$), $C_{13}$ with a leaf, $C_{12}$
with a pendant path of length $2$, and $C_{14}$. For each of the $12$,
all $242{,}830$ gadget attachments were enumerated and an isolating
set of size $\le2$ recorded as a witness
(`certificates/a1/witnesses.txt`). An independently written verifier
regenerates the configuration list and checks that each witness
isolates its graph (`VERIFY OK`). The completeness of the $H$
enumeration rests on the correctness of `geng`; the count agreement
with A002905 is a cross-check, not an independent generation.

Hence tcnt $=0$ with $a=1$ does not occur, and from now on $a\ge2$.

## 7. tcnt $=0$ with $a\ge2$: cascade decomposition

We decompose $G$ by repeatedly removing branch gadgets, using a
piece-internal criterion (this is essential: judging branch vertices
in $G$ rather than in the current piece misclassifies pieces near
attachment points).

A *piece* $P$ is a component remaining after removing some gadgets;
edges from removed gadgets into $P$ are *stubs*, their endpoints in
$P$ *attachment points*. An *internal branch* of $P$ is a vertex $w$
with $\deg_P w=3$, $r_P(w)=6$ (types B/C/triangle inside $P$). If $P$
has an internal branch, remove its gadget ($N_P[w]$, plus for type C
the extra leaf $l'$ of the degree-$3$ neighbour) and continue with
the components; otherwise $P$ is a *base piece*.

**Stub avoidance.** No stub touches $N_P[w]$ for an internal branch
$w$; hence $w$ is a branch vertex of $G$ with $r_G(w)=6$, and no stub
from an earlier gadget touches a later gadget: $e_{gg}=0$. Indeed, if
$\sigma\ge1$ stubs touched $N_P[w]$, then $r_G(w)=6+\sigma$ and
$u_G(w)=6+\sigma-h_G(w)$; every value is excluded: $u_G\ge7$ or
$u_G=6$ with $h_G\ge1$ by §5, and $u_G\le5$ would need $h_G\ge2$,
contradicting $(*)$. The same applies to the type-C vertex $d$ and
its leaf $l'$. Each gadget therefore accounts for exactly $6$ edges,
stub counts are $3$ (type B), $2$ (type C, triangle), $1$ (triangle
type $(3,3,2)$, $e_{int}=2$), and with $t$ gadgets and base pieces
$C_p$,

$$\sum_p m(C_p)=m_G-6t,\qquad D:=t-S\equiv12\pmod{13},
  \quad S:=\sum_p s'(C_p).$$

Also every degree-$3$ vertex of $G$ has $r_G\le6$ ($r_G=7$ is the
$u=7$ case of §5 when $h=0$, and $h\ge1$ is excluded there too), and
$\Delta(G)\le3$.

**Base pieces.** A base piece $P$ has $\Delta(P)\le3$ and
$r_P\le5$ at every degree-$3$ vertex ($r_P=6$ would be an internal
branch; $r_P\ge7$ is impossible under $\Delta(G)\le3$). These two
conditions alone classify $P$ completely, defect pieces included.
For a degree-$3$ vertex $w$ with neighbour degrees $d_1,d_2,d_3$ and
$e_{int}$ edges among the neighbours,
$r_P(w)=3+\sum(d_i-1)-e_{int}\le5$. If $e_{int}=0$ the neighbour
degrees are $(1,1,1)$, $(1,1,2)$, $(1,1,3)$ or $(1,2,2)$ (the last
is type A; the others are defect types, e.g. two leaves at a path
endpoint). If $e_{int}=1$ (a triangle at $w$) they are $(2,2,1)$,
$(2,2,2)$ or $(3,2,1)$, and in the last case the degree-$3$
neighbour's third neighbour is forced to be a leaf. If $e_{int}=2$
the degrees are forced to $(3,2,2)$ and $P$ is the diamond
($K_4$ minus an edge, $m_P=5$), saturated. If $e_{int}=3$ then
$P=K_4$ and $r_P=6$, not a base piece.

Delete the leaves of $P$; the remaining core $H$ has maximum degree
$\le2$ except possibly at a triangle vertex $w$ of type $(2,2,2)$:
there $r_P(w)=5$, so $w$ is *not* an internal branch, and an
arbitrarily long tail can continue from its third neighbour. This
is a *triangle cap*: $w$ is joined to two degree-$2$ vertices
$a,b$ that are joined to each other, and to the first vertex of a
core path. (An earlier draft of this argument wrongly claimed
triangle-core defect pieces have $m_P\le6$; the $(2,2,2)$ cap is a
counterexample, and the charging argument in §8–§9 is therefore
carried out for the full classification below.) Removing the cap
pair $\{a,b\}$ leaves a connected graph of maximum degree $\le2$
in which $w$ has degree $1$, hence a path, not a cycle. With no
cap, $H$ itself is a path, a cycle, or a single vertex. So, writing
$q$ for the number of core vertices (cap vertices $a,b$ not
counted; the cap vertex $w$ is the core endpoint), $\ell$ for the
number of leaves, and $m_P$ for the number of edges, a base piece
is one of:

- *path*: core path, $m_P=q-1+\ell$, at most $2$ leaves at each
  endpoint, at most $1$ at internal core vertices ($q=1$: at most
  $3$ leaves, a star);
- *cycle*: core cycle, $q\ge3$, $m_P=q+\ell$, at most $1$ leaf per
  core vertex;
- *cap1*: a triangle cap at one end of a core path,
  $m_P=q+2+\ell$, no leaves at the cap end, at most $1$ internally,
  at most $2$ at the far endpoint;
- *cap2*: triangle caps at both ends, $m_P=q+5+\ell$, no leaves at
  either end, at most $1$ internally;
- *diamond*: $m_P=5$, saturated.

Adjacent degree-$3$ vertices occur only inside this list (endpoint
with two leaves next to a degree-$2$ vertex, the double-star
$q=2$ with two leaves at each end, a triangle $q=3$ with two
leaves, and small $q\le3$ exceptions); shapes with adjacent
internal leaves, or a leaf at a cap vertex $w$ or at the next core
vertex, have $r_P=6$ somewhere and are not base pieces. Centres of
an isolating set may be taken on core vertices: a leaf centre can
be replaced by its parent, and a cap centre $a$ by $w$, in each
case enlarging $N[\cdot]$ and preserving isolation and coverage of
prescribed points (likewise for the diamond). The special pieces
$C_{13}$, $C_{12}^+$, $C_{12}$ and isolated vertices ($m=0$) have
$s'=0$; the single edge ($m=1$) is special in §8.

Two structural facts about the first cascade steps are used to know
the decomposition is meaningful (in particular that the exceptional
assembly below is the only place where an extremal piece is already
tight-assembled): $H$ ($E_1$, $a\ge2$) is not all-A (§5), and if it
has an internal branch its decomposition is an $E_8$ piece plus
$s'=0$ pieces (slack sum $3$; $s'=1$ pieces are smaller $E_7$'s,
$s'=2$ would need an $s'=1$ partner), with $C_{12}$-containing splits
$C_{12}+E_9$, $C_{12}+E_8+E_1$, $C_{12}+C_{12}+E_{10}$ etc. excluded
by neighbour-choice constructions using the Saving Lemma for
$E_8/E_9$ and (L4) for tight pieces. The tight-containing split
survives only as the exceptional assembly $a=2$, $H=P_9$ (stubs at
both endpoints) $+$ $C_{12}^+$ (stub at the leaf) $+$ a type-B gadget,
which indeed has $\iota(H)=4$; attaching a further gadget to it in
all ways (including shared isolated-vertex stubs; $13{,}944$ type-B,
$600$ each triangle types, $24$ type-C and $24$ type-T4 configurations
in the superset encoding) always gives $\iota(G)\le4$
(`certificates/check_fix3.cpp`). Similarly the next piece
$K$ ($E_8$, $m=13a-5$) is not all-A (spacing bound for $a\ge3$;
core-plus-leaves enumeration, $46{,}368$ configurations with
$\iota\le2$, for $a=2$, $m=21$), and its splits are $E_2$ plus $s'=0$
pieces or $E_1+E_1$, with $C_{12}$-containing splits excluded as
above. The cascade therefore either continues through single
extremal pieces or splits into pieces that are again decomposed;
either way it ends in the base-piece decomposition above. (The final
charging argument in §8–§9 in fact only needs the decomposition,
$e_{gg}=0$, $r_G\le6$, and the base-piece structure.)

**Saving one gadget.** Choosing the centres of all gadgets and
optimal isolating sets in all base pieces gives
$\sum_p\iota(C_p)+t=2a+1+(D+1)/13$ vertices. Saving one gadget —
omitting its centre, or for a triple-bad gadget (below) choosing a
neighbour instead — gives one fewer. So if $D\le-14$ we are already
done, and in general saving $r$ gadgets contradicts $\iota(G)=2a+1$
when $r\ge(D-12)/13+2$. A gadget can be *omitted* if in every base
piece with $\iota\ge1$ its attachment points there are covered by
$N[D_p]$ for an optimal isolating set $D_p$, and its residue together
with the $\iota=0$ pieces it touches contains no $P_9$ (other gadgets
are removed by their centres, and $e_{gg}=0$ keeps residues apart
except through $m\le1$ pieces; §8 shows the residue union through
such pieces still contains no $P_9$ under the feasibility rules
there). A *triple-bad* gadget is a type-B
gadget whose three stubs land in one tight/$C_{12}$ piece at points
not coverable by an optimal set; it can instead be *neighbor-saved*:
choose the neighbour towards a non-leaf attachment point $x$, deleting
the centre and $x$, and isolate the piece minus $x$ with pendants at
the other two points by one vertex (Pend2). A gadget that can be
neither omitted nor neighbor-saved is *bad-alone*. By the Saving
Lemma and (Pair2), a bad-alone gadget has a witness of one of three
kinds: (i) it is triple-bad — but then it is neighbor-savable, so this
does not occur for bad-alone gadgets; (ii) its residue together with
$\iota=0$ pieces contains a $P_9$; (iii) in some piece with
$\iota\ge1$ and $s'\ge2$ its $1$–$3$ attachment points are not
covered by any optimal set (one point can fail only if $s'\ge6$,
by §2). There is no piece
with $s'=1$ (smaller $E_7$).


## 8. $D\ge12$: maximal feasible packing and the Charge Lemma

Make one *item* per gadget; selecting an item means saving that
gadget (omit, or neighbor-save if triple-bad). A set $O$ of items is
*feasible* if in every base piece $C_p$:

- general piece (not tight/$C_{12}$/$m\le1$): the prescribed points
  $X_p$ of selected items are covered by $N[D_p]$ for an optimal
  isolating set $D_p$ of $C_p$;
- tight/$C_{12}$ piece: $X_p$ is covered as above, or exactly one
  selected item is triple-bad for this piece and no other selected
  item touches it (neighbor-save);
- $m=0$ piece: at most one selected item touches it;
- $m=1$ piece ($P_2$, $s'=2$): at most one selected item touches
  it, the same special rule as for $m=0$. This rule is necessary:
  up to $3$ stub tokens can land on a $P_2$, so without it
  $B_p\le s'_p$ would be false there. With it, a blocked item at an
  $m=1$ piece implies a selected item already touches it, and the
  Charge Lemma holds there as shown below.

Usage $u_j(p)$ is the stub multiplicity, except $2$ for a triple-bad
item at its tight piece and $1$ for touching an $m\le1$ piece;
$\sum_p u_j(p)\le3$ for every item. A feasible $O$ yields an
isolating set of size $\sum_p\iota(C_p)+t-|O|$: centres of unselected
gadgets, optimal sets covering each $X_p$ (one vertex for a
neighbor-saved piece), residues of $\le5$ vertices, all other
boundary edges cut at covered attachment points. The only way two
selected residues could join is through an $m\le1$ piece, and the
special rule lets a selected residue continue through such a piece
on at most one side, the other stubs being cut at covered points;
by gadget type the longest path in the resulting residue union has
at most $6$ vertices (type B: leaf–$x$–$a$–$w$–$b$–$m_0$ vertex;
type C and T4: $6$; triangle type: $5$), so it contains no $P_9$.

Take $O$ inclusion-maximal feasible. Every unselected item is blocked
at some piece; charge it to one such piece, $B_p$ charges at $C_p$,
$L_p=\sum_{j\in O}u_j(p)$.

**Charge Lemma.** $B_p\le3L_p+s'(C_p)$ for every piece.

Then $t-|O|\le\sum B_p\le3\sum L_p+S\le9|O|+S$, so
$|O|\ge\lceil D/10\rceil$. For $D=13k+12$, $k\ge0$ (i.e. $D\ge12$),
$\lceil D/10\rceil\ge k+2=(D-12)/13+2$, exactly the number of savings
needed in §7: contradiction. Note this closes $D=12$ as well as
$D\ge25$; no separate packing inequality is needed. It remains to
prove the Charge Lemma.

*Tight/$C_{12}$ pieces* ($s'=0$, stub tokens $d_p\le6$: attachment
points on the cycle are pairwise non-adjacent, since a stub from a
degree-$2$ port makes its endpoint type B in $G$, and a stub from a
degree-$3$ port can only land on the $C_{12}^+$ leaf or an $m=0$
piece). If a triple-bad item is selected, $L_p=2$ and
$B_p\le d_p\le6=3L_p$. Otherwise $X=X_p$ is covered: $|X|\ge2$ gives
$B_p\le6\le3|X|\le3L_p$; $|X|=1$ forces every blocked item to use
$\ge2$ tokens here (singletons are covered with $X$ by (Pair2)), so
$B_p\le d_p/2\le3$; $|X|=0$ blocks nothing (a triple-bad item would
be feasible as a special selection). *$m\le1$ pieces:* if a selected
item touches it, $L_p=1$ and $B_p\le3$ for $m=0$; for $m=1$ the
token model below gives $B_p\le d_p\le4\le3L_p+s'_p=5$ (the actual
token count is at most $3$). If no selected item touches it,
$B_p=0$: an item blocked only here could simply be added.

*General pieces.* $C$ is a base piece from the classification in
§7 (path, cycle, cap1, cap2, or diamond) with $q$ core vertices,
$\ell$ leaves, $m$ edges, $s'=2m-13\iota(C)\ge0$ by $T(<m_G)$
($C_{12}$ corrected to $s'=0$). Since $L_p\ge|X|$, it suffices to
bound $B(X)$, the maximum number of items whose support together
with the covered set $X$ is uncoverable, by $3|X|+s'$. Pieces with
$\iota(C)=0$ and $m\ge2$ are direct: no selected item needs to touch
them and $B(X)\le d\le s'=2m$ by the token bound below (for
$m\le20$ this is part of the finite check; for $m\ge21$ it is the
token bound). The diamond ($m=5$, $\iota=0$) is included there.

*Token model and bound.* Let $\mu(x)$ be the number of stub tokens
at an attachment point $x$ ($\deg_C x\le2$). Every actual
configuration satisfies, and we argue in the superset model defined
by, the following constraints: $\mu(x)\le3-\deg_C x$
($\Delta(G)\le3$); if $\deg_C w=3$ then
$\sum_{u\sim w}\mu(u)\le6-r_C(w)$ ($r_G(w)\le6$); and if
$\deg_C x=2$ with $\mu(x)=1$ and $C$-neighbours $a,b$, then
$\sum_{u\sim x}\mu(u)\le4-\deg_C a-\deg_C b+[a\sim b]$ ($r_G(x)\le6$,
stub origins have degree $\ge2$ and are adjacent to no other vertex
of $C$, so the internal-edge count at $x$ in $G$ is $[a\sim b]$).
Charge each token to a core vertex: a core point to itself, a leaf
point to its parent, cap points $a,b$ to the cap vertex $w$. An
internal core vertex carries $\le1$ token: with a leaf it has
degree $3$ and $r_C=5$, so the leaf carries $\le1$ token and the
core point none; without a leaf the core point carries $\le1$. A
path endpoint carries $\le2$ (two leaves: leaf tokens sum to $\le2$
since $r_C=4$, less in the small adjacent-degree-$3$ cases; one
leaf: core and leaf tokens sum to $\le2$, a double leaf token being
incompatible with a core token; no leaf: $\mu\le2$). A cap endpoint
carries $\le1$, since $r_C(w)=5$ gives
$\mu(a)+\mu(b)+\mu(c)\le1$ for the next core vertex $c$. Adjacent
charged core vertices (positions $i,i+1$ with $1\le i\le q-3$, and
everywhere on a cycle) cannot both carry tokens: leaf/leaf would be
adjacent internal leaves, excluded in §7; leaf/core violates the
degree-$3$ constraint at the leaf's parent; core/core violates the
degree-$2$ point constraint, whose right-hand side is $\le0$ (the
endpoint exception is blocked from the other side). At a path end
$a_0+a_1+a_2\le3$ for the charged counts, with $a_2=0$ if $a_1=1$;
at a cap end $a_0+a_1+a_2\le2$, with $a_1=0$ if $a_0=1$. Hence the
total token count $d$ satisfies, for $q\ge6$,
$d\le\lfloor q/2\rfloor$ (cycle),
$d\le6+\lceil(q-6)/2\rceil$ (path),
$d\le5+\lceil(q-6)/2\rceil$ (cap1),
$d\le4+\lceil(q-6)/2\rceil$ (cap2),
and $d\le8$ for $q<6$ by capacities.

*Greedy arc bound.* Optimal centres may be taken on the core (§7).
For a residual core segment $[l,r]$ between centres, the longest
path through it has $s+\text{(left extension)}+\text{(right
extension)}$ vertices, where $s=r-l+1$ and an extension is the leaf
indicator at that segment end — except at a cap end, where the path
through the two cap vertices makes the extension $2$. (A path
through an internal leaf has at most $s+1$ vertices, so this value
dominates.) Two leaves at a path endpoint still contribute only the
single indicator: a path using both is leaf–endpoint–leaf, $3$
vertices. The segment is isolated iff this value is $\le8$. For
$m\ge21$ this gives $\iota(C)\le\lfloor(m+4)/11\rfloor$ for
path/cap pieces and $\iota(C)\le\lfloor(m+10)/11\rfloor$ for cycle
pieces, by greedy maximal spacing. In the path/cap case ($K\ge3$
centres; $K\le2$ is trivial at $m\ge21$) the first centre is the
largest position whose prefix segment is isolated (position $7$–$9$
for a path, $5$–$7$ for a cap, whose prefix extension is $2$), and
each subsequent centre advances by the largest
$\delta\in[9,11]$ whose segment is isolated ($\delta=9$ always
works; $\delta=10$ needs a leaf missing at one segment end;
$\delta=11$ needs both missing), with the obvious fallback to the
last core vertex when an advance would overshoot. Counting block
contributions as core-segment length plus leaves (cap edges, $3$
per cap, assigned to the end blocks), the contributions sum to
$m+1$; every advance block contributes $\ge11$ (if $\delta=10$ is
maximal, a leaf at a $\delta=11$ segment end lies in the block; if
$\delta=9$ is maximal, leaves at both $\delta=10$ segment ends do).
The first block contributes $\ge20$, not merely $18$: maximality of
the first centre and of the first advance force leaves that make up
the difference in every case (path: first centre at $9,8,7$ gives
contributions $\ge18+2,19+1,20$; $17+3,18+2,19+1$; $16+4,17+3,18+2$
for $\delta=9,10,11$ respectively; cap: $\ge21$ for first centre
$7$ or $6$, and $\ge20$ for first centre $5$, where maximality
forces a leaf at position $4$). The last advance block and the
final block together contribute $\ge10$ ($\ge12$ for cap2,
including its cap edges): an advance of $\delta'\ge11$ already
contributes $\ge11$; $\delta'=10$ or $9$ contributes $\delta'+1$ by
the same leaf argument; $\delta'=8$ occurs only when the suffix is
not isolated, which forces a leaf contributing $1$ to one of the
two blocks; and the fallback advance by $9$ when $\delta'=10$ is
impossible has leaves at both segment ends, contributing $\ge11$.
Summing, $m+1\ge20+11(K-3)+10=11K-3$, i.e. $K\le(m+4)/11$. In the
cycle case, advance from position $0$ by maximal gaps until the
wrap segment is isolated (if a wrap gap of $10$ or $11$ is blocked
only by end leaves, advance once more by $9$); block contributions
sum to $m$, maximal-gap advance blocks contribute $\ge11$ each, a
remaining wrap block contributes $\ge1$, and a final advance-plus-
wrap pair contributes $\ge12$ by the end-leaf argument, so
$m\ge11K-10$ in all cases.

*Blocked-item bounds.* If every single extra point $y\notin X$ keeps
$X\cup\{y\}$ coverable ("$t\ge2$"), blocked items have support
$\ge2$, so $B(X)\le d/2$. Otherwise ("$t=1$") every blocked item uses
a token outside $N[D]$ for an optimal $D$ covering $X$; in
particular $B(X)\le d$, and $B(X)\le d-1$ if $X\ne\emptyset$.

For $m\ge21$ these bounds close the lemma on paper, for every
family in §7. *Path/cap:* $B(X)\le d\le s'$ for all $X$. Indeed,
writing $m=11k+r$, the arc bound gives $s'\ge9k+2r$ if $r\le6$ and
$s'\ge9k+2r-13$ if $r\ge7$; for a path
$d\le(q+7)/2=(m+8-\ell)/2$, and $d\le s'$ reduces to
$8-\ell\le7k+3r$ ($r\le6$, true since $k\ge2$) and
$34-\ell\le7k+3r$ ($r\ge7$; the right side is $\ge35$ for $k\ge2$,
and for $k=1$ the condition $m\ge21$ forces $r=10$, giving $37$).
Cap1 has $d\le(m+3-\ell)/2$ and cap2 less, so the same computation
applies. *Cycle, $t\ge2$:* $B(X)\le d/2\le m/4\le(9m-130)/11\le s'$.
*Cycle, $t=1$, $X\ne\emptyset$:* $B(X)\le d-1\le m/2-1$ against a
budget of at least $s'+3$; this is arithmetic for $m\ge25$, and for
$m=21,22,23,24$ the arc bound gives $\iota\le2,2,3,3$,
$s'\ge16,18,7,9$, $d-1\le9,10,10,11$, budgets $\ge19,21,10,12$.
*Cycle, $t=1$, $X=\emptyset$:* here $B\le d\le\lfloor q/2\rfloor$,
and if $\lfloor q/2\rfloor\le2m-13\lfloor(m+10)/11\rfloor$ we are
done. Otherwise, writing $m=11k+r$ ($r=0$ never fails) gives
$26>7k+3r+\ell$; with $m\ge21$ and $\ell\le q/2$ (adjacent internal
leaves are excluded), the only possibilities are exactly
$m=23$ with $(q,\ell)\in\{(16,7),(17,6),(18,5),(19,4),(20,3),
(21,2),(22,1),(23,0)\}$; $m=24$ with
$(q,\ell)\in\{(20,4),(21,3),(22,2),(23,1),(24,0)\}$; $m=25$ with
$(q,\ell)\in\{(24,1),(25,0)\}$; and $m=34$ with $(q,\ell)=(34,0)$.
(In particular $m=33$, $\ell=1$ is not a failure case.) For
$q\le22$ we show $\iota\le2$, whence $s'\ge20>d$: for $q\le18$ two
opposite centres leave segments of $\le6$ core vertices; for
$q=19,20,21,22$ count centre-pair offsets blocked by leaves —
$q=19$: a leaf pair at the ends of a length-$7$ segment blocks at
most $\ell=4$ of $19$ offsets; $q=20$: leaf pairs at distance $6$
block at most $2\ell\le8$ of $20$; $q=21$: end leaves of length-$8$
segments and leaf pairs at length-$7$ segment ends block at most
$3\ell\le9$ of $21$; $q=22$: segment-end leaves block at most
$4\ell\le8$ of $22$ — so a good offset exists. For
$q=23,24,25$ ($\ell\le1$) and $q=34$ ($\ell=0$), every singleton
is coverable, contradicting $t=1$: if $\iota$ is below the arc
bound ($3$, resp. $4$) then $s'$ is larger and $B\le d\le s'$;
otherwise cover the singleton $y$ by a centre at $y$ itself if $y$
is a core point, or at its parent if $y$ is a leaf point, and place
centres at arc positions $7$ and $15$ (resp. $7$, $16$, $25$) on the
remaining arc of core length $q-3\in[20,22]$ (resp. $31$), leaving
residual segments of $\le6$ core vertices, isolated even with end
leaves. This completes the $m\ge21$ case, cap pieces included.

For $m\le20$ the lemma is a finite check over the full §7
classification (`certificates/charge_check_generalized.py 20`):
all $46{,}108$ canonical shapes (path, cycle, cap1, cap2, diamond;
endpoint leaf multiplicities and triangle caps included). Shapes
with $\Delta>3$ or $r_P>5$ at a degree-$3$ vertex are not base
pieces and are excluded ($35{,}707$ shapes); no shape has $s'<0$,
as $T(<m_G)$ requires; the only $s'=0$ shapes are $C_{12}$,
$C_{12}^+$ and $C_{13}$ (the tight classification of §2, handled by
the special-selection rule above); $10{,}308$ shapes are trivial by
$s'\ge d_{bound}$, where $d_{bound}$ is the token bound above; the
$2$ representations of the $m=1$ piece are the special case above.
The remaining $88$ nontrivial shapes (path $57$, cycle $29$, cap1
$1$, cap2 $1$) are checked for every coverable $X$ with
$3|X|+s'<d_{bound}$, verifying
$B(X)\le\min(d_{out},\lfloor d_{\max}/t\rfloor,
I_{\max}+\lfloor(d_{\max}-I_{\max})/2\rfloor)\le3|X|+s'$,
where $d_{\max}$, $I_{\max}$ and $d_{out}$ are computed by a DP
over core charge groups in the token model above ($d_{\max}$:
maximum blocked tokens; $I_{\max}$: maximum blocked tokens at
incompatible points $y$ with $X\cup\{y\}$ uncoverable; $d_{out}$:
minimum over optimal $D$ covering $X$ of the maximum blocked
tokens outside $N[D]$), so the DP dominates every actual stub
configuration; $X$ values the DP finds infeasible cannot arise
from an actual packing. The result is $0$ failures. The model
itself is validated by `certificates/test_model.py`: on all shapes
with $m\le14$ the segment criterion for residual isolation agrees
with exact longest-path computation ($130{,}049$ tests, $0$
mismatches), and the token DP agrees with brute-force enumeration
of $\mu$ ($1{,}716$ tests, $0$ mismatches). The modelling claim —
that the token constraints above really bound every actual stub
configuration, in particular the stub-origin degree and
non-adjacency facts from the gadget types — remains the part of
this certificate a reader should audit first.

## 9. $D\le-1$: all gadgets bad-alone

If some gadget is not bad-alone, saving it directly (omit or
neighbor-save, §7) gives $\iota(G)\le2a+(D+1)/13\le2a$, a
contradiction; and
$D\le-14$ is impossible by the standard construction (§7). So
$D=-1$, $S=t+1$, and every gadget is bad-alone. Charge each gadget to
a witness piece (§7): for kind (iii) the piece where its support is
uncoverable; for kind (ii) an $\iota=0$ piece on the residue $P_9$
with longest segment. Let $B_p$ be the number charged to $C_p$.
Then $B_p\le s'(C_p)$: for $\iota(C_p)\ge1$ the charged supports are
token-disjoint uncoverable supports, which is the $X=\emptyset$ case
of the Charge Lemma (§8, now including defect and cap pieces); for
$\iota(C_p)=0$ and $m_p\ge2$, $B_p\le d_p\le s'(C_p)=2m_p$ by the
token bound; for $m_p=1$ witness charging is impossible by the
interval counting in (I) below, so $B_p=0$; tight/$C_{12}$/$m=0$
pieces get $B_p=0$ (their only possible witness kind is triple-bad,
which is neighbor-savable). Hence $\delta_p:=s'(C_p)-B_p\ge0$ and
$\sum_p\delta_p=S-t=1$: exactly one piece has $\delta_p=1$ (so
$B_p=s'(C_p)-1$ there), the rest have $\delta_p=0$.

**Classification.** The piece with $\delta_p=1$ is one of:
(E) $m=14$, $\iota=2$, $s'=2$; (P) $P_9$ ($m=8$, $\iota=1$, $s'=3$,
$B_p=2$); (I) $\iota=0$, $m=2$ (the $m=1$ piece already has
$B_p=0$, $\delta_p=2$). No cap piece occurs.

Indeed, for $m_p\le20$ this is a finite check over the full §7
classification (`certificates/check_delta.py`): for every canonical
shape with $s'>0$ it computes the §8 upper bound
$\min(d_{out},\lfloor d_{\max}/t\rfloor,
I_{\max}+\lfloor(d_{\max}-I_{\max})/2\rfloor)$ on $B(\emptyset)$ in
the token model, and the only shapes where this bound reaches
$s'-1$ (so $\delta_p\le1$ is not excluded) are $7$ cycle shapes
with $m=14$, $\iota=2$, $s'=2$; $3$ representations of $P_9$;
$\iota=0$ shapes with $m=2$; and the $m=1$ special piece. In
particular no cap1/cap2 shape survives. For $m_p\ge21$: path/cap
pieces satisfy $s'-d_p\ge2$ by the arc bound and token bound
arithmetic of §8, except possibly path pieces with $m_p=29$,
$\ell\le1$, which are included in `check_delta.py` directly
($\iota=2$, $s'=32$, upper bound $\le14$); cycle pieces with all
supports of size $\ge2$ satisfy $B_p\le d_p/2$, which with the
$s'$ lower bound from the arc bound gives $\delta_p\ge2$, and if a
singleton bad point exists, taking it as a centre leaves an arc
piece with $\iota\le\max(2,\lfloor m_p/11\rfloor)$, again giving
$\delta_p\ge2$. So $\delta_p=1$ forces $m_p\le20$ and the list
above.

**Excluding (I).** An $m=1$ piece charged by a gadget would need the
residue $P_9$ to have a segment of length $\le1$ in it, but stub-port
distances in the residue are $\le2$ (type B/C), $1$ (triangle), and
the total length is then $\le1+1+2+1+2=7<8$: impossible, so $B_p=0$,
contradicting $\delta_p\le1$. For $m=2$ pieces ($P_3$), a charged
gadget needs segments of length $2$ on both sides, hence a second
$m=2$ piece; counting tokens over all $m=2$ slack pieces gives
$2\sum B_p\ge6N>4N\ge$ total token capacity: contradiction.

**Excluding (E).** The charged gadget has support of size $3$ (no
uncoverable pair), so it is type B with all stubs into this piece.
Neighbor-save it: for a suitable support point $x$, deleting $x$ and
attaching pendants at the other two support points leaves a graph
with $\iota\le1$, in all $7$ cycle $m=14$ shapes above and all
blocked triple supports (`check_generalized.py`: worst neighbor-save
$\iota=1$, no failing shape). Together with the other gadget centres
and optimal piece sets this saves one gadget: $\iota(G)\le2a$,
contradiction.

**Excluding (P).** Two gadgets are charged to the $P_9$ piece, with
supports of size $\ge2$; a support is uncoverable only if it contains
two points at distance $\ge3$. Attaching one pendant to a tight,
$C_{12}$, $m\le1$, $P_9$ or $m=14$ piece does not increase its
$\iota$ (for $m\le1$ the result is $P_2$ or $P_3$; the rest is a
finite check, `check_generalized.py`). If either support is
not the endpoint pair $\{0,8\}$, neighbor-save that gadget at a
non-endpoint support point: $P_9$ minus that point with pendants is
$P_9$-free after one more centre, and the outside stub, if any, lands
as a pendant on a piece of the listed kinds, costing nothing extra.
If both supports are $\{0,8\}$, omit both gadgets and cover the
endpoints with centres $\{1,7\}$ in the $P_9$ (one more than
$\iota(P_9)=1$); the at most two outside stub points are covered in
their pieces (Pair2, resp. no uncoverable pair at $m=14$, resp.
singletons), or land in $m\le1$ pieces, where the residue union
(two residues joined through at most one $P_2$, or extended by
dead-end $m\le1$ pieces) has longest path $\le8$ vertices. Either way one gadget is saved net:
$\iota(G)\le2a$, contradiction.

But $\sum\delta_p=1$ requires a piece with $\delta_p=1$.
Hence $D=-1$ with all gadgets bad-alone is impossible. This completes
$Q(m)$, and with §3–§4 the simultaneous induction, hence the theorem. ∎


## 10. Computational certificates

All scripts are in `certificates/`. Python scripts need only the
standard library and should be run from inside `certificates/` (they
import each other); C++ scripts need a C++17 compiler. No randomness
is used in any certificate below (search/annealing scripts used during
development are not part of the proof and are not included).

| Script | What it checks | Run |
|---|---|---|
| `attach_lemma.py` (+ `fast_iota.py`, `gadget_s1.py`) | (L1)–(L5) for $C_{13}$, $C_{12}^+$; failures exactly at the $C_{12}^+$ leaf, where (L2)/(L3b) hold | `python3 attach_lemma.py` |
| `coverage.py`, `coverage3.py`, `coverage4.py` | (Pair2), (Pend2), (Del2Pend) for $C_{13}/C_{12}^+/C_{12}$; pendant facts | `python3 coverage.py` etc. |
| `check_alla.cpp` | all-A spacing constructions on all leaf subsets, base cases $m=20,26,27,33$ (corroboration; §5 is a paper proof) | `g++ -O2 -std=c++17 -o check_alla check_alla.cpp && ./check_alla` |
| `check_finite.py` | §5 branch types: $u=7$ all configurations ($685{,}281$ enumerated, $0$ failures) and $u=6$, $p+t\ge1$ residual/bad modes ($6{,}777$ enumerated, $0$ failures); includes a self-test of the $\iota$ branching test | `python3 check_finite.py selftest`, `python3 check_finite.py u7small`, `python3 check_finite.py u7big`, `python3 check_finite.py u6` |
| `check_fix3.cpp` | §4 finite attachments ($m\equiv6$: $\Delta=4$, $h=1$, zero-component variants), §7 exceptional assembly attachments incl. shared zero stubs, $a=2$ all-A $K$ piece ($m=21$); $226{,}108$ cases, $0$ failures | `g++ -O2 -std=c++17 -o check_fix3 check_fix3.cpp && ./check_fix3` |
| `a1/check_a1.cpp`, `a1/verify.cpp`, `a1/extremal14.txt`, `a1/witnesses.txt` | §6: $12$ extremal $m=14$ graphs from `geng` enumeration of $450{,}141$ connected graphs; $242{,}830$ gadget attachments with isolating witnesses; independent verifier | `cd a1 && ./run.sh` (needs `geng`, or downloads/builds nauty 2.8.9); witness check alone: `g++ -O2 -std=c++17 -o verify verify.cpp && ./verify extremal14.txt witnesses.txt` |
| `charge_check_generalized.py` | §8 Charge Lemma for general pieces with $m\le20$ over the full §7 classification (path/cycle/cap1/cap2/diamond, defect pieces and triangle caps included): $46{,}108$ canonical shapes, $35{,}707$ excluded as non-base ($r_P>5$ or $\Delta>3$), $10{,}308$ trivial, $88$ nontrivial checked, $3$ tight/$C_{12}$ shapes ($s'=0$, special selection), $2$ representations of the $m=1$ special piece; $0$ failures | `python3 charge_check_generalized.py 20` |
| `test_model.py` | Validation of the §8 model: segment criterion vs exact longest path on all shapes $m\le14$ ($130{,}049$ tests, $0$ mismatches); token DP vs brute-force $\mu$ enumeration ($1{,}716$ tests, $0$ mismatches) | `python3 test_model.py` |
| `check_delta.py` | §9 $\delta_p=1$ classification for $m\le20$ over the full §7 classification, plus the $m=29$, $\ell\le1$ path shapes: only $7$ cycle $m=14$ shapes, $P_9$, $\iota=0$ $m=2$ shapes and the $m=1$ special piece reach the bound $s'-1$; no cap shape survives | `python3 check_delta.py` |
| `check_generalized.py` (+ `classify_small.py`) | §9 (E)/(P) exclusions: neighbor-save bound for the $7$ $m=14$ shapes and pendant bounds for tight/$C_{12}$/$P_9$/$m=14$ pieces | `python3 check_generalized.py` |
| `charge_check.py`, `enumerate_pieces2.cpp`, `check_borderline.py`, `check_singleton.py` (+ `classify.py`, `classify_small.py`) | Superseded corroboration from an earlier draft whose piece model omitted defect/triangle-cap pieces; not used in the proof above (the $14$ tight/$C_{12}$ "failures" printed by `charge_check.py` at $X=\emptyset$ are the special-selection cases) | optional |

Honest limitations. (1) The finite enumerations are only as complete
as their modelling: that every actual configuration appears in the
enumerated superset (attachment patterns up to automorphism in §5,
the token model of §8 including its stub-origin degree and
non-adjacency facts, the base-piece classification of §7) is argued
in the text but is the most audit-worthy part. An earlier draft's
charging check omitted defect pieces — path endpoints with two
leaves, small adjacent degree-$3$ pairs, and triangle caps with
arbitrarily long tails — and its $m=1$ piece violated the charge
bound without the special feasibility rule; §7–§9 above are the
repaired version, with the classification proved from
$r_P\le5$ alone, the arc bound reproved including endpoint leaves
and caps, the $m\le20$ check rerun over all $46{,}108$ shapes, and
the $\delta$ classification rechecked with no cap shape surviving.
(2) The $m=14$ enumeration in §6 depends on nauty `geng`
correctness (the count $450{,}141$ agrees with OEIS A002905, a
cross-check, not an independent generation), and the §5 finite
enumerations rest on their pattern-orbit/automorphism modelling.
(3) The proof was assembled from pieces that were adversarially
audited against each other during development (audit rounds found
and repaired real gaps: missing $r=7$ branch types, $h\ge1$ cases,
the all-A path offset, cascade interface definitions, false
packing inequalities replaced by the Charge Lemma, and the defect-
piece omission above), but it has not had independent human peer
review. The remaining dependencies are exactly the modelling items
in (1)–(2), the cascade facts $e_{gg}=0$ and $r_G\le6$, the tight
classification and attachment facts (P2)/(Pend2) of §2, and the
gadget-type/stub facts feeding the token model. (4) Novelty is
"no prior result found" as of 2027-01-02, with the Left to Solve
check at search level only.

## References

- Liang, Wu, *$P_k$-isolation of Graphs*, Taiwanese J. Math. 30(5)
  (2026), 895–912. ($k\in\{5,6,7\}$; conjecture for $k\ge8$.)
- M. Shreif, *$P_8$-Isolation of Connected Graphs*,
  arXiv:2612.48394v1 (2026-12-30). (The $k=8$ proof adapted in §3.)
- Companion records in this repository: `liang-wu-k25` and
  `liang-wu-k24` (counterexamples for $k=25$ and $k=24$; with the
  present note the remaining open range is $10\le k\le23$).
