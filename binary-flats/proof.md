# Binary flats at the critical growth rate

Hoechang Ray Kim, 2027-01-01.

Preprint v1 · [PDF](binary-flats.pdf) · [Sources and verification](README.md) · Not peer reviewed

**Abstract.** We classify minimal infinite families of finite simple matroids closed under taking flats when the lower exponential growth rate is at most two. The possibilities are the free, binary affine and binary projective classes. In particular, outside the free class the sharp lower bound on the limit inferior of the rank-$`k`$ maximum size divided by $`2^k`$ is $`1/2`$, attained only by the binary affine class. The key step is a counting argument. We choose a small flat with many embeddings and record, for every coordinate of a large ambient basis, which points of the flat use it. The count forces the limiting distribution to be uniform on one basis of the flat. Uniformity on this basis and its immediate neighbours suffices. The absence of singleton traces on circuits then forces binary representability.

## 1. The question

All matroids are finite and simple, taken up to isomorphism. A family is *hereditary* if it contains the restrictions of its members to all flats. A hereditary family is *minimal infinite* if it is infinite and every proper hereditary subfamily is finite. Write

```math
g_{\mathcal{F}}(k)=\sup\{|E(M)|: M\in\mathcal{F},\ r(M)=k\}.
```

Unbounded rank ensures each rank occurs. At any rank, a point bound is equivalent to a finite slice, since a bounded ground set allows only finitely many systems of independent sets. An independent flat of rank $`m`$ is a flat consisting of $`m`$ independent points.

Ge [2, Conjecture 1.5] asks whether the only minimal infinite families are the free class and the classes of projective or affine geometries over individual finite fields. Include the empty matroid in each class. In positive rank $`k`$ the binary geometries are $`\operatorname{PG}(k-1,2)`$ and $`\operatorname{AG}(k-1,2)`$.

**Theorem 1.**
Let $`\mathcal{F}`$ be a minimal infinite hereditary family. If

```math
\liminf_{k\to\infty} g_{\mathcal{F}}(k)^{1/k}\le 2,
```

then $`\mathcal{F}`$ is the free class, the binary projective class or the binary affine class.

In particular, for every nonfree minimal infinite family, we obtain

```math
\liminf_{k\to\infty}\frac{g_{\mathcal{F}}(k)}{2^k}\ \ge\ \frac12 .
```

Indeed, if the lower exponential rate exceeds two the ratio tends to infinity. Otherwise the two nonfree possibilities have sizes $`2^k-1`$ and $`2^{k-1}`$ in positive rank. Equality characterizes the binary affine class. Each standard class is minimal, with one member per rank and flats of every smaller rank. This leaves Ge's question open above base two.

Stone [5] obtained a family-dependent lower bound $`c2^k`$ when an independent flat is forbidden. We use his support argument in Section 2. Lemma 3 extracts binary flats from the near-extremal count. We also give a direct proof of the binary case of Geelen and Kroeker [4] used in the final step.

## 2. Many supports of almost half the rank

For a basis $`B`$ of $`M`$, let $`\operatorname{supp}_B(x)`$ be the unique minimal subset of $`B`$ spanning $`x`$. It is $`\{x\}`$ for $`x\in B`$ and otherwise is the fundamental circuit minus $`x`$. A coordinate $`b\in B`$ belongs to $`\operatorname{supp}_B(x)`$ precisely when $`x`$ is outside the hyperplane $`\operatorname{cl}_M(B-\{b\})`$. Consequently

```math
y\in\operatorname{cl}_M(X)\quad\Longrightarrow\quad
 \operatorname{supp}_B(y)\subseteq\bigcup_{x\in X}\operatorname{supp}_B(x).
\qquad (1)
```

In particular no coordinate occurs on exactly one point of a circuit.

**Lemma 2 (Support selection after Stone).**
Let $`\mathcal{F}`$ be hereditary of unbounded rank with $`g_{\mathcal{F}}(k)<\infty`$ for every $`k`$. Suppose no member has a rank-$`m`$ independent flat for some fixed $`m\ge 2`$. For every sufficiently large $`n`$ there is an $`M_n\in\mathcal{F}`$ with a basis $`B_n`$ of size $`n`$ such that

1. a nonempty $`A\subseteq B_n`$ occurs as a support exactly when $`|A|\in S`$, for one unbounded set $`S`$ independent of $`n`$,
2. for some $`s_n=n/2+O(1)`$, every $`s_n`$-subset of $`B_n`$ is a support.

**Proof.**
We give the details of [5, Sections 2–4]. In a sufficiently large basis colour each $`s`$-set by whether it is the support of a point. For fixed $`N`$, repeated finite Ramsey selection for $`s=1,\dots,N`$ gives an $`N`$-set homogeneous separately at every size. Passing to its closure preserves the colours of its subsets, by uniqueness of supports.

Take $`N`$ tending to infinity. By diagonal selection the colours at each fixed size eventually stabilize. Write $`S`$ for the sizes with positive limiting colour. We have $`1\in S`$. Each finite initial segment of the colours occurs on a basis of the corresponding size, by taking a further subset and its closure.

For $`a_1,\ldots,a_m\in S`$, realize disjoint supports of these sizes on such a basis and choose one point on each. They are independent by (1). Their closure contains another point $`y`$. A circuit consisting of $`y`$ and a subcollection indexed by $`I`$ has $`|I|\ge 2`$ by simplicity. Every coordinate used by the points indexed by $`I`$ must occur on $`y`$ since their supports are disjoint. By (1) the reverse inclusion holds as well. Thus $`\sum_{i\in I}a_i\in S`$.

Choose a multiset from $`S`$ of maximum cardinality having no submultiset of at least two terms with sum in $`S`$. It has between one and $`m-1`$ terms. Let $`D`$ be its sum. Appending $`t\in S`$ creates a qualifying sum using $`t`$, so $`S`$ meets $`[t+1,t+D]`$. Starting at 1 gives the desired bounded distance to $`n/2`$. Realize the first $`n`$ colours to finish.
∎

**Why support counts alone fall short.**
For $`m=4`$ the abstract set of positive integers $`S=\{s:s\equiv 1\pmod 3\}`$ satisfies the sum condition, since the sum of all four entries works. Yet its contribution to the support count is only

```math
\sum_{\substack{0\le s\le n\\s\equiv1\bmod 3}}\binom ns
  =\tfrac13\big(2^n+2\operatorname{Re}(\omega^{-1}(1+\omega)^n)\big)
  =2^n/3+O(1),
  \qquad \omega=e^{2\pi i/3}.
```

This is a limitation of counting sizes alone. No matroid realizing this example is assumed. The next step exploits how support patterns constrain basis exchanges.

## 3. From many distinct supports to a binary flat

**Lemma 3 (Binary extraction).**
Fix integers $`d\ge 2`$ and $`L\ge d`$. There are $`\epsilon>0`$ and $`N`$ with the following property. Let $`M`$ have a basis of size $`n\ge N`$ with $`r>L`$ distinct supports. If every rank-$`d`$ flat has at most $`L`$ elements and

```math
|E(M)|\le 2^n e^{\epsilon n}, \qquad r-L\ge 2^n e^{-\epsilon n},
```

then $`M`$ has a binary rank-$`d`$ flat.

This lemma also holds without simplicity. Here we count ground-set elements, including loops and parallel copies. A loop has empty support. No separate bound on support multiplicities is assumed. A set of representatives for distinct supports will be used only on a distinguished basis of the small flat.

**Proof.**
If this fails, take counterexamples with $`n\ge d`$ tending to infinity and $`\epsilon`$ tending to zero. Fix an ordering of each ambient basis $`B_n`$. Choose a set $`R_n`$ of one representative per support. The number of ordered independent $`d`$-tuples from $`R_n`$ is at least $`(r-L)^d=2^{dn-o(n)}`$: before each choice the closure extends to a rank-$`d`$ flat, so at most $`L`$ points are excluded.

Label the closure of each tuple by $`1,\dots,h`$, with the tuple first and all other labels assigned once for this tuple. Here $`h\le L`$. Write $`x_e`$ for the point labelled $`e`$. At each $`b\in B_n`$ record the vector

```math
v_b(e)=\mathbf{1}_{\{b\in\operatorname{supp}_{B_n}(x_e)\}}\qquad (1\le e\le h).
```

Retain a largest group with the same labelled matroid $`Q`$ and the same histogram of the $`v_b`$. There are boundedly many labelled matroids and at most $`(n+1)^{2^L}`$ histograms per matroid. At least $`2^{dn-o(n)}`$ tuples remain. Pass to a subsequence with $`Q`$ fixed and the normalized histograms $`P_n`$ converging to a distribution $`P`$ on $`\{0,1\}^{E(Q)}`$. Write $`V`$ for a row of law $`P`$. Each circuit of $`Q`$ is an ambient circuit. The prohibition on singleton traces in (1) therefore passes to $`P`$.

**A word count.**
Consider $`q^n e^{-o(n)}`$ distinct words on $`q`$ letters. Mark a fixed subset of the positions. Suppose two distinct letters have respectively $`u_n`$ and $`w_n`$ occurrences in those positions in every word, with $`u_n/n\to u`$ and $`w_n/n\to w`$. Then $`u=w`$. Indeed, give these two letters weights $`1+t`$ and $`1-t`$ in the marked positions, with all other weights one, for $`-1<t<1`$. The sum of the product weights over the entire word space is $`q^n`$. Each retained word has weight $`(1+t)^{u_n}(1-t)^{w_n}`$. Bound their total by $`q^n`$, take logs and divide by $`n`$. In the limit,

```math
u\log(1+t)+w\log(1-t)\le 0 .
```

The derivative at the maximum $`t=0`$ vanishes, proving the assertion. The marked positions may vary with $`n`$.

**One exchange suffices.**
Write $`A=[d]`$ for the distinguished basis. The words on $`2^d`$ letters obtained by restricting the $`v_b`$ to $`A`$ recover the original ordered tuples, since those points are representatives. Apply the word count with all positions marked to every pair of letters. Thus $`V|_A`$ is uniform.

Let $`A'=C\cup\{y\}`$ be a basis obtained by replacing $`a\in A`$ by $`y\notin A`$, so $`C=A-\{a\}`$. In the retained group, fix a most frequent actual point $`x_y`$. There are at most $`2^n e^{o(n)}`$ possibilities for this point. Hence at least $`2^{(d-1)n-o(n)}`$ tuples remain. The positions with $`v_b(y)=1`$ are now fixed, as are the positions with $`v_b(y)=0`$.

The word on $`C`$ determines all its points, each still in $`R_n`$. Together with $`x_y`$ these points span the entire small flat, leaving at most $`L^d`$ choices for the original ordered tuple. Writing $`K_L`$ for the number of possible labelled matroids, we obtain a lower bound on the number of distinct words on $`C`$,

```math
\frac{(r-L)^d}{K_L(n+1)^{2^L}\,|E(M)|\,L^d}
       \ \ge\ 2^{(d-1)n-o(n)}.
```

Apply the word count separately with each of the two sets of positions marked. The requisite frequencies are marginals of the same $`P_n`$, even if different exchanges select different subgroups. For every $`z\in\{0,1\}^{d-1}`$ and $`b\in\{0,1\}`$ this gives

```math
\Pr(V|_C=z,V(y)=b)=2^{-(d-1)}\Pr(V(y)=b).
```

This argument never divides by the probability of a potentially rare bit.

The fundamental circuit of $`y`$ with respect to $`A`$ contains $`a`$. On the event $`V|_C=0`$ the bits $`V(a)`$ and $`V(y)`$ agree, since the circuit has no singleton trace. Hence

```math
\Pr(V(y)=1)=\Pr(V(y)=1\mid V|_C=0)
 =\Pr(V(a)=1\mid V|_C=0)=\tfrac12 .
```

Thus the law on $`A'`$ is uniform. We have used only exchanges from $`A`$.

**Fundamental circuits.**
For $`y\notin A`$ write $`D_y`$ for its fundamental circuit. Each deletion from $`D_y`$ is contained in $`A`$ or one of the neighbouring bases just treated. Consequently every proper marginal on $`D_y`$ is uniform. The probabilities of any two strings differing in one bit sum to $`2^{1-|D_y|}`$. Starting from a singleton of probability zero and walking on the cube shows that every odd string has zero probability. By nonnegativity every row of positive probability satisfies, simultaneously for all $`y\notin A`$,

```math
V(y)=\sum_{a\in D_y-\{y\}} V(a)\quad\text{over }\mathbb{F}_2 .
```

Each of the $`2^d`$ assignments on $`A`$ has positive probability and now determines a unique full row. The support of $`P`$ is therefore a $`d`$-dimensional linear space $`W`$, with the uniform distribution.

**All bases and all circuits.**
For any basis $`B`$ of $`Q`$, a row of $`W`$ vanishing on $`B`$ vanishes everywhere. Otherwise an element outside $`B`$ with bit one would give a singleton on its fundamental circuit relative to $`B`$. Thus projection $`W\to\mathbb{F}_2^B`$ is injective and hence bijective by dimension. This is where linearity, obtained using only the first exchanges, replaces any control of support multiplicities.

The uniform law on $`W`$ now projects uniformly onto every basis. For any circuit all its proper subsets extend to bases, so the same cube argument gives even parity on that circuit. Take a basis of $`W`$ as the rows of a matrix. Every basis of $`Q`$ yields independent columns, and every circuit yields a zero column sum. This matrix represents $`Q`$ over $`\mathbb{F}_2`$, contradicting the choice of the counterexamples.
∎

**Relation to entropic matroids.**
At the end of the argument, the base-two entropy of each marginal equals its rank. A basis of the subset is uniform, and the other bits are determined. Abbe and Spirkl [1, Theorem 7] show that every 2-entropic matroid is binary. Here the main step is producing the distribution from a count of ambient supports.

For example, on the four-point line $`U_{2,4}`$ the singleton prohibition on triples leaves only words of weights $`0,3,4`$. Uniformity on pairs forces the zero word and each weight-three word to have mass $`1/4`$. The all-ones word would require mass $`-1/4`$. Compare the obstruction in [1, Lemma 8].

## 4. Application to hereditary families

**Corollary 4.**
Let $`\mathcal{F}`$ be hereditary of unbounded rank with finite point bounds at each rank and $`\liminf g_{\mathcal{F}}(k)^{1/k}\le 2`$. If for some $`m\ge 2`$ no member has an independent rank-$`m`$ flat, then $`\mathcal{F}`$ contains the entire class of binary affine geometries or the entire class of binary projective geometries.

**Proof.**
Fix $`d\ge 2`$ and use $`L=g_{\mathcal{F}}(d)`$. Choose ranks $`n`$ tending to infinity with $`g_{\mathcal{F}}(n)\le 2^n e^{o(n)}`$. Lemma 2 supplies rank-$`n`$ members with $`r\ge\binom n{s_n}=2^{n-o(n)}`$ distinct supports. Since $`L`$ is fixed, both inequalities of Lemma 3 hold eventually. Thus $`\mathcal{F}`$ has binary members of arbitrarily large rank.

Let $`m\ge 2`$ be a forbidden independent rank. For each $`k\ge m`$, Geelen and Kroeker [4, Theorem 1.2] with $`p=2`$ give a rank-$`k`$ independent, binary affine or binary projective flat in a sufficiently large binary member. The first option would give an independent rank-$`m`$ flat. One of the other two types occurs for unbounded $`k`$, and its flats supply every smaller rank.
∎

**Proof of Theorem 1.**
For any member $`T`$, the members without a flat isomorphic to $`T`$ form a proper hereditary subfamily, hence a finite set. This includes all other members of rank $`r(T)`$. Thus each rank contains finitely many members and the ranks are unbounded, as in Ge [2, Lemma 2.1]. If every free matroid occurs, minimality gives the free class. Otherwise Corollary 4 supplies an infinite hereditary subclass, which again must be the whole family.
∎

**A direct binary step.**
For clarity we detail the special case of [4] used above. Fix $`k\ge 2`$. If binary matroids of unbounded rank avoided all three rank-$`k`$ types, their flat closure would still avoid them. Apply the support selection argument in Lemma 2 with $`m=k`$. Obtain the unbounded set $`S`$ such that arbitrarily large bases realize precisely the supports of sizes in $`S`$. In a binary representation written in basis coordinates, each point is the indicator of its support. The rank slices are bounded since a simple binary matroid of rank $`n`$ has at most $`2^n-1`$ points.

Use $`2^k`$ coordinates indexed by words in $`\mathbb{F}_2^k`$. For $`1\le i\le k`$ let $`b_i`$ be the vector of $`i`$th bits of all the words. Every nonempty sum has weight $`w=2^{k-1}`$, by pairing words differing in one selected bit. If $`w\in S`$, all nonzero sums occur, giving a projective flat. Otherwise choose $`s\in S`$ with $`s>w`$. Adjoin $`s-w`$ fresh coordinates on which all $`b_i`$ are one. Nonempty even sums still have weight $`w`$, and odd sums have weight $`s`$. Take the ambient basis large enough for all these coordinates and use zero elsewhere. The $`b_i`$ are independent because no nonempty sum vanishes. Exactly the odd sums occur in their span, giving an affine flat. Either outcome contradicts avoidance.

**Scope.**
A noncanonical minimal infinite family would have $`g_{\mathcal{F}}(k)\ge(2+\epsilon)^k`$ eventually for some family-dependent $`\epsilon>0`$. This leaves faster growth open. Unlike [3], the argument assumes no excluded uniform minor. The size bound applies to the full rank slice along a subsequence.

## References

1. E. Abbe and S. Spirkl, *Entropic matroids and their representation*, [arXiv:1909.12175v1](https://arxiv.org/abs/1909.12175v1) (2019).

2. W. Ge, *Unavoidable flats and minimal infinite hereditary families of matroids*, [arXiv:2612.42281v1](https://arxiv.org/abs/2612.42281v1) (2026).

3. W. Ge, *Unavoidable flats in matroids excluding a uniform minor*, [arXiv:2610.41096](https://arxiv.org/abs/2610.41096) (2026).

4. J. Geelen and M. E. Kroeker, *Unavoidable flats in matroids representable over prime fields*, [Combinatorica **44** (2024), 1169–1176](https://doi.org/10.1007/s00493-024-00112-4). Numbering follows [arXiv:2309.15185v1](https://arxiv.org/abs/2309.15185v1).

5. B. Stone, *A sharp exponential flat-growth barrier for hereditary matroid families without independent flats*, [public manuscript, commit `f54c942`](https://github.com/blakestone-x/math/blob/f54c94261054817e82c684423b15ba7cabd9745b/Combinatorics/Ge-HereditaryMatroids-SharpExponentialFlatGrowth-20261231/manuscript.tex) (31 December 2026).

*Formalization.* The [Lean package](lean/) contains a second statement of the results. See `Reference015.lean`. The comparison proofs are in `Bridge.lean`.

*Disclosure.* OpenAI Codex assisted with the arguments, literature search, Lean formalization and writing. No priority claim is made.
