# proof-records

Mathematical preprints and Lean proof records by Hoechang Ray Kim. Earlier reports retain their original bylines.

## Preprints and companion note

**[Symmetric 2-plex partitions for abelian groups with elementary abelian Sylow 2-subgroups](symmetric-plexes/README.md)**

[Paper · PDF, 7 pages](symmetric-plexes/symmetric-plexes.pdf) · [Lean verification](symmetric-plexes/README.md#what-the-computer-checked) · v1 · 2 January 2027

Can the addition table of an abelian group be split into symmetric sets of cells that use every row, column and symbol exactly twice? This proves the case of a conjecture of Cavenagh and Wanless in which the Sylow 2-subgroup is elementary abelian of order at least four and the group is not a 2-group. The cases not already covered by their paper are those in which every odd prime factor of the order is at least 11. No human has reviewed the proof.

**[Extremal abelian square-free words on four letters](abelian-spectrum/README.md)**

[Paper · PDF, 9 pages](abelian-spectrum/abelian-spectrum.pdf) · [Lean verification](abelian-spectrum/README.md#verification) · v1 · 1 January 2027

How long can a word avoid adjacent anagrams if every single-letter insertion creates one? On four letters every length from 12 onwards occurs, with exponentially many examples at each length. This extends the [earlier fixed-cap construction](abelian-extremal/README.md). External peer review is pending.

**[Binary flats at the critical growth rate](binary-flats/README.md)**

[Paper · PDF, 6 pages](binary-flats/binary-flats.pdf) · [Full proof](binary-flats/proof.md) · [Lean verification](binary-flats/README.md#what-the-computer-checked) · v1 · 1 January 2027

Which minimal infinite families of simple matroids closed under flats have lower exponential growth rate at most two? The three possibilities are the free, binary affine and binary projective classes. This preprint includes comparison proofs for six independently restated targets. External peer review is pending.

**[Sharp matching bounds for completions of triangle-free graphs](sharp-matching/README.md)**

[Paper · PDF, 17 pages](sharp-matching/sharp-matching.pdf) · [Results, citation and verification scope](sharp-matching/README.md#main-results) · v1 · 27 December 2026

How can edges be added to a triangle-free graph without creating a triangle? If the graph is close to maximizing a score that combines edges and vertex deletions, the paper bounds how many added edges must be discarded to leave a matching.

**[Two results on deleting vertices from triangle-free graphs](sharp-matching/deletion-counts.md)**

For a triangle-free graph on at least 50 vertices requiring at least five colors, let $D$ count how many edges it falls short of the maximum in this class at the same order. Deleting at most $11+D$ vertices leaves an induced complete bipartite graph, possibly with an empty part. The bound is attained whenever $n\ge\max(50,49+2D)$. The note also shows that for each fixed color requirement $k\ge3$ and all sufficiently large orders, the minimum deletion counts among graphs maximizing the sum of edges and minimum deletions form an integer interval.

The preprint has not undergone external peer review. It makes no priority claim. Page 16 maps results to Lean declarations. The paper and note are available here, with the Lean development kept separately.

## Erdős problem #1011 · Lean proof records

How many edges can a triangle-free graph have if it needs at least five colors? The next edge count forces a triangle in every graph of that order requiring at least five colors.

| Vertices | Maximum edges | First count forcing a triangle | Report | Reproduce | Verification record |
|---:|---:|---:|---|---|---|
| 41 | 311 | 312 | [28 Dec 2026](erdos1011-41/report.md) | [Instructions](erdos1011-41/report.md#reproduce-the-exact-published-result) | [Local root and source audit](erdos1011-41/verification/) |
| 42 | 329 | 330 | [26 Dec 2026](erdos1011-42/report.md) | [Instructions](erdos1011-42/report.md#reproduce-the-exact-published-result) | [Build logs and hashes](erdos1011-42/verification/) |
| 43 | 347 | 348 | [26 Dec 2026](erdos1011-43/report.md) | [Instructions](erdos1011-43/report.md#reproduce-the-exact-published-result) | [Build logs and hashes](erdos1011-43/verification/) |
| 44 | 366 | 367 | [24 Dec 2026](erdos1011-44-45/report.md) | [Instructions](erdos1011-44-45/README.md#reproduce) | [Axiom records](erdos1011-44-45/axioms.txt) |
| 45 | 385 | 386 | [24 Dec 2026](erdos1011-44-45/report.md) | [Instructions](erdos1011-44-45/README.md#reproduce) | [Axiom records](erdos1011-44-45/axioms.txt) |

- **[41](erdos1011-41/README.md)** has 38,970 reachable local modules. The unconditional exact root and numeric theorem checked against real local dependencies, using the standard three axioms only. The package has a complete source manifest and retained module receipts; no standalone full Lake build or CI success is asserted.
- **[42](erdos1011-42/README.md) and [43](erdos1011-43/README.md)** each have 12,223 reachable local modules. The local builds used caches and the packages share 12,222 source records. Both record standard axioms only. The reports credit prior computer-assisted work and explain what an independent rebuild would require.
- **[44 and 45](erdos1011-44-45/README.md)** share a 2,201-module build. The full build on one machine did not retain axiom output. The recorded axiom output comes from a separate cloud run that used placeholders for 1,736 batch modules. The full build and axiom output have yet to be captured together.

## OEIS and conjecture records

| Sequence | Result | Date | Record |
|---|---|---|---|
| A051709 | Finiteness of solutions to $\sigma(n)+\varphi(n)-2n=k$ for fixed $k\ge3$, with $n\le(k-1)^3$ | 29 Dec 2026 | [Record](a051709/README.md) |
| A067787 | Completeness of the list $\pi(\sigma(n))=\varphi(n)$: exactly ten values | 29 Dec 2026 | [Record](a067787/README.md) |
| A075997 | Residue form of the alternating floor sum $\lfloor n/2\rfloor-\lfloor n/3\rfloor+\cdots$ | 30 Dec 2026 | [Record](a075997/README.md) |
| A158993 | Completeness of the zeroless digit-$\varphi$ list: exactly fifteen values | 30 Dec 2026 | [Record](a158993/README.md) |
| A250030 | Ianakiev's Conjecture 2: for $n>5$, $n$ does not divide $S(n)$ except $n=8,9$ | 29 Dec 2026 | [Record](a250030/README.md) |
| A275288 | Five power conjectures proved: $a(2^n)=3\cdot2^n$, $a(3^n)=2\cdot3^n$, $a(5^n)=4\cdot5^n$, $a(6^n)=6^n$, $a(7^n)=4\cdot7^n$ | 31 Dec 2026 | [Record](a275288/README.md) |
| A295433 | Linear-form divisibilities $6n-1$, $12n-1$, $8n+1$ with sharp constants 35 and 95095 | 31 Dec 2026 | [Record](a295433/README.md) |
| A285487 | $\limsup a(n)/n\le1$ (upper half of the conjecture $a(n)\sim n$ only) | 30 Dec 2026 | [Record](a285487/README.md) |
| A307091 | Supercongruence $a(np^r)\equiv a(np^{r-1})\pmod{p^{2r}}$ for the alternating sum of squared binomial coefficients, all primes $p\ge3$ | 30 Dec 2026 | [Record](a307091/README.md) |
| A307740 | Every multiply-perfect number is a term: $k\mid\operatorname{lcm}(\tau(k),\sigma(k))$ | 30 Dec 2026 | [Record](a307740/README.md) |
| A333593 | Bala $B<0$ slice: $p^{3r}$ tower for $1\le A<b$, $p\ge5$ | 30 Dec 2026 | [Record](a333593/README.md) |
| A333905 | Closed-form correction: Barker recurrence holds for $n>8$, not $n>6$ | 29 Dec 2026 | [Record](a333905/README.md) |
| A336687 | Ren's iteration conjecture: iterating $f(n)=\tau(\sigma(n))\sigma(\tau(n))$ reaches one of seven cycles | 29 Dec 2026 | [Record](a336687/README.md) |
| A357057 | Boundary-ratio prime pattern for the Doudna variant A356886: repeated prime, then growing runs of single primes | 30 Dec 2026 | [Record](a357057/README.md) |
| A361883 | Bala's supercongruence for A361883/A361886, the case $m\ge4$ | 29 Dec 2026 | [Record](a361883/README.md) |
| A364611 | Boundary formulas for the $D(p)$ greedy permutations, $p\ge5$ | 29 Dec 2026 | [Record](a364611/README.md) |
| A374717 | De Vlieger's closed form for the greedy permutation | 29 Dec 2026 | [Record](a374717/README.md) |
| A377193 | Conjecture (ii): terms with the same squarefree kernel appear in increasing order | 30 Dec 2026 | [Record](a377193/README.md) |
| A380756 | Involution and boundary formulas for the greedy permutation | 29 Dec 2026 | [Record](a380756/README.md) |
| Abelian length spectrum | Exact length spectrum and exponential lower bounds for extremal words on four letters | 1 Jan 2027 | [Record](abelian-spectrum/README.md) |
| Symmetric 2-plexes | Partitions of addition tables into symmetric 2-plexes when the Sylow 2-subgroup is elementary abelian of order at least 4 and the group is not a 2-group (new when all odd prime factors are at least 11) | 2 Jan 2027 | [Record](symmetric-plexes/README.md) |
| Binary flats | Critical-rate classification and sharp lower bound $1/2$ for nonfree minimal infinite families | 1 Jan 2027 | [Record](binary-flats/README.md) |
| Guo–Schlosser 3 | Conjecture 3, case $d=3$: truncated sum $\equiv0\pmod{\Phi_n^2}$ for $n\equiv5\pmod6$ | 30 Dec 2026 | [Record](guo-schlosser3/README.md) |
| Liu 6.1 | Liu's Conjecture 6.1, B branch only (Zagier B sequence supercongruence); identified exposition gaps remain | 29 Dec 2026 | [Record](liu61/README.md) |
| Sun 1.2(i) | Remaining slice of Sun's Conjecture 1.2(i) completed ($p\equiv2\pmod3$, $a>1$, incl. $p=3$) | 30 Dec 2026 | [Record](sun12/README.md) |
| Sun 22 | Sun's Conjecture 22 supercongruence extended to general odd $n$ (key identity cited from prior work) | 29 Dec 2026 | [Record](sun22/README.md) |
| σ(n)=2φ(n) | Squarefree solutions with exactly four prime factors: exactly eight values | 30 Dec 2026 | [Record](sigma2phi/README.md) |
| A357963 | Permutation and primes in natural order for the new-prime-divisor greedy sequence | 30 Dec 2026 | [Record](a357963/README.md) |
| σ(n)=4φ(n) | Even solutions with exactly three prime factors: exponents are 1, divisor parametrization | 30 Dec 2026 | [Record](sigma4phi/README.md) |
| lattice5d | Completeness gap in 5-dimensional free admissible lattices closed (85 types); Zenodo DOI 10.5281/zenodo.25761042 | 29 Dec 2026 | [Record](lattice5d/README.md) |
| σ(n)=aφ(n) | Squarefree, $\omega=4$, $a\ge3$: exactly 20 solutions | 30 Dec 2026 | [Record](sigma-aphi/README.md) |
| vote-tower | Vote-number odd power sums: new slice $r\ge9$, uniform odd $r\ge3$ | 30 Dec 2026 | [Record](vote-tower/README.md) |
| σ(n)=aφ(n), ω=5 | Squarefree with exactly five prime factors: 40 solutions for $a=2$, 27 for $a=3$ | 31 Dec 2026 | [Record](sigma-omega5/README.md) |
| σ(n)=aφ(n), ω=6 | Squarefree with exactly six prime factors: 557 solutions for $a=2$, 276 for $a=3$ | 31 Dec 2026 | [Record](sigma-omega6/README.md) |
| rich lines | $3n+4$ lines through at least $n$ of $n^2$ points for every even $n\ge6$, and $\liminf T_n(n^2)/n\ge3.05$ (hand proof + exact computation; no human refereeing, Lean only for $n=32$, even $n\le200$, and large-$n$ $3.01n$) | 1 Jan 2027 | [Record](rich-lines/README.md) |
| Extremal abelian squares | Infinitely many extremal abelian-square-free words over four letters (Ter-Saakov–Zhang Conjecture 4.2) | 1 Jan 2027 | [Record](abelian-extremal/README.md) |
| Liang–Wu path isolation | Counterexample at $k=25$ (also $k=26,27$): twice-subdivided GP(8,3) has $\iota(G,P_{25})\ge5>144/29$; remaining open range then $9\le k\le24$ | 1 Jan 2027 | [Record](liang-wu-k25/README.md) |
| Liang–Wu path isolation | Counterexample at $k=24$: non-uniformly subdivided GP(7,2) has $\iota(G,P_{24})=5>138/28$; remaining open range then $9\le k\le23$ | 2 Jan 2027 | [Record](liang-wu-k24/README.md) |
| Liang–Wu path isolation | Conjecture holds at $k=9$: every connected graph $G\not\cong C_{12}$ has $\iota(G,P_9)\le 2m/13$; remaining open range $10\le k\le23$ | 2 Jan 2027 | [Record](liang-wu-k9/README.md) |

| A086552 | Part (2) of the conjecture is false: least $x$ with $\tau(x)/\tau(x-1)=17$ is $x=983040$, but $x-1=241\cdot4079$ is composite | 1 Jan 2027 | [Record](a086552/README.md) |

| A349890 | Triangle is a permutation of the positive integers; stated recurrence also proved | 1 Jan 2027 | [Record](a349890/README.md) |

| A365028 | Two parameterised binomial-sum identities proved in stronger arbitrary-parameter form (supercongruence not addressed) | 1 Jan 2027 | [Record](a365028/README.md) |

| σ/φ jump 8 | No composite simultaneous jump of length 8 ($\varphi$ and $\sigma$ both increase by 8) when both numbers are squarefree or have at most three prime factors with multiplicity; unrestricted case open | 2 Jan 2027 | [Record](sigma-phi-jump8/README.md) |

| A186372 | Permutations whose block leaders have exactly two inversions: count is $\binom{n+2}{6}$ | 2 Jan 2027 | [Record](a186372/README.md) |

| A378145 | Both conjectured triangle identities proved (weighted row sums give a later row and Catalan numbers) | 2 Jan 2027 | [Record](a378145/README.md) |

Each record states its own novelty level and verification scope. Novelty is generally at the level of "no proof found" in the sources checked on the record date; an unindexed prior proof may exist. See [CONTRIBUTING.md](CONTRIBUTING.md) for the record format.

## Checking the files

Run `python3 scripts/check_records.py` from the repository root with Python 3. The [script](scripts/check_records.py) checks local links in this index, both preprint PDF checksums, and the files and logs listed by hash in the [41](erdos1011-41/verification/final-checks.json), [42](erdos1011-42/verification/final-checks.json) and [43](erdos1011-43/verification/final-checks.json) records. For Lean builds and axiom checks, follow the reproduction links above.

## Licenses

The [abelian spectrum preprint](abelian-spectrum/README.md#citation-and-license), the [binary flats preprint](binary-flats/README.md#citation-and-license), the [symmetric 2-plex preprint](symmetric-plexes/README.md#citation-and-license) and the [sharp matching preprint and companion note](sharp-matching/README.md#citation-and-license) use [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). Repository code and formal proof reports use the [MIT license](LICENSE). Vendored sources retain their own terms, including the [Apache-2.0 license](erdos1011-44-45/vendor/erdos1011/LICENSE) and [notice](erdos1011-44-45/vendor/erdos1011/NOTICE) for Agrawal's Erdős #1011 infrastructure.
