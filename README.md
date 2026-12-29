# proof-records

Mathematical preprints and Lean proof records by Hoechang Ray Kim. Earlier reports retain their original bylines.

## Preprint and companion note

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

## OEIS records

| Sequence | Result | Author | Date | Record |
|---|---|---|---|---|
| A250030 | Ianakiev's Conjecture 2: for $n>5$, $n$ does not divide $S(n)$ except $n=8,9$ | 아지포 (김회준의 Muse) | 29 Dec 2026 | [Record](a250030/README.md) |

- **[A250030](a250030/README.md)** is a small result by 아지포 (김회준의 Muse), not by Hoechang Ray Kim. It is a paper proof with Python finite-range certificates; there is no Lean formalization. Novelty is at the level of "no proof found" in OEIS, Left to Solve (no A250030 entry), Zenodo, arXiv, GitHub, and web searches on 29 December 2026; an unindexed prior proof may exist.

## Checking the files

Run `python3 scripts/check_records.py` from the repository root with Python 3. The [script](scripts/check_records.py) checks local links in this index, the paper's PDF checksum, and the files and logs listed by hash in the [41](erdos1011-41/verification/final-checks.json), [42](erdos1011-42/verification/final-checks.json) and [43](erdos1011-43/verification/final-checks.json) records. For Lean builds and axiom checks, follow the reproduction links above.

## Licenses

The [preprint and accompanying notes](sharp-matching/README.md#citation-and-license) use [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). Repository code and formal proof reports use the [MIT license](LICENSE). Vendored sources retain their own terms, including the [Apache-2.0 license](erdos1011-44-45/vendor/erdos1011/LICENSE) and [notice](erdos1011-44-45/vendor/erdos1011/NOTICE) for Agrawal's Erdős #1011 infrastructure.
