# Binary flats at the critical growth rate

Hoechang Ray Kim, 2027-01-01.

**Preprint v1** · [PDF, 6 pages](binary-flats.pdf) · [Full proof](proof.md) · [LaTeX source](binary-flats.tex) · [Lean sources](lean/) · [Verification record](lean/verification/report.json)

## How slowly can a nonfree family grow?

Take a family of finite simple matroids, counted up to isomorphism. Suppose it contains every restriction of a member to a flat. Call such a family *minimal infinite* if it is infinite and every proper subfamily with the same closure property is finite. Write $g(k)$ for its largest number of points at rank $k$.

If $\liminf_{k\to\infty}g(k)^{1/k}\le 2$, then the family is the free class, the binary affine class, or the binary projective class. For **every** nonfree minimal infinite family,

```math
\liminf_{k\to\infty}\frac{g(k)}{2^k} \ge \frac12,
```

with equality exactly for the binary affine class. Its rank-$k$ members have $2^{k-1}$ points for positive $k$.

The key step is Lemma 3 on pages 3–5. Record which elements of a basis are needed to span each element. Near the critical growth rate, enough distinct records force a flat of prescribed rank that is representable over the binary field. The proof controls one exchange from a distinguished basis. It allows many elements to share a record.

## Scope and prior work

This addresses the lower exponential rate at most two in [Conjecture 1.5](https://arxiv.org/abs/2612.42281v1). The classification at faster rates remains open. The preprint has not undergone external peer review.

- [Stone](https://github.com/blakestone-x/math/blob/f54c94261054817e82c684423b15ba7cabd9745b/Combinatorics/Ge-HereditaryMatroids-SharpExponentialFlatGrowth-20261231/manuscript.tex) gives the support selection method and a family-dependent exponential lower bound.
- [Abbe and Spirkl](https://arxiv.org/abs/1909.12175v1) give the binary characterization of 2-entropic matroids and a four-point obstruction. Here the distribution must first be obtained from counts.
- [Geelen and Kroeker](https://arxiv.org/abs/2309.15185v1) treat prime-field representations. The proof includes a direct binary argument. [Ge’s excluded-minor theorem](https://arxiv.org/abs/2610.41096) uses a different hypothesis.

The literature check through 1 January 2027 (KST) included arXiv, the cited texts, and public GitHub code, issues and pull requests. No prior proof of the support-count extraction or this critical-rate classification was found there. Citation tracking was incomplete, including rate limits on OpenAlex. No priority claim is made.

## What the computer checked

The [reference](lean/Reference015.lean) describes families of labelled finite matroids, with finiteness measured up to isomorphism. The [development](lean/ProofLab/GeGrowth/Final.lean) works on the quotient by isomorphism. The [comparison proofs](lean/ProofLab/GeGrowth/Bridge.lean) connect these descriptions, including the standard geometries and the two growth statistics.

An AI agent restated the targets from the paper after the main proof had been written, without reading the Lean development. The authoring and verification tasks shared conventions about types and encodings. The reference was frozen before writing the comparison proofs. Both kernels checked the same solution against a separately built challenge on the same machine with shared mathlib dependencies.

| Reference target | Content |
|---|---|
| Classification | Theorem 1 |
| Lemma3 | Exponential bounds, a closed set of exact rank, and equivalence of independence for every subset |
| Corollary | An entire binary affine or projective subclass under a forbidden independent flat |
| LowerBound | The universal lower bound outside the free class |
| Equality | Both implications in the equality case |
| Attainment | The affine family satisfies the hypotheses and attains the bound |

The [challenge](lean/verification/Challenge.lean) contains six deliberately blank proof slots. It is compiled outside the solution search path. Both external checkers must justify each named slot from the proof. The [axiom list](lean/verification/axioms.txt) records only the three standard Lean axioms. The comparison checks formal statements. Assessing how the definitions reflect the paper and whether the result is new requires separate review.

## Reproduction

Use the [pinned Lean toolchain](lean/lean-toolchain), mathlib 4.37.1, Python 3 and GNU `sha256sum`. From this directory, run

```sh
cd lean
lake exe cache get
python3 verification/check.py
```

The [script](lean/verification/check.py) checks the [reference hashes](lean/verification/reference.sha256), builds and audits the development, compiles the reference separately, exports both sides and checks all six targets with `con-leche` and `con-ron` in verified comparison mode. The final JSON line gives the fresh results. The recorded run used Linux and cached mathlib dependencies. To typeset the paper, run `pdflatex binary-flats.tex` twice in this directory.

## Citation and license

Hoechang Ray Kim (2027). *Binary flats at the critical growth rate*. Preprint, version 1. https://github.com/ray-math/proof-records/tree/main/binary-flats

OpenAI Codex assisted with the arguments, literature search, formalization, verification and writing. The AI reviews do not constitute external peer review.

© 2027 Hoechang Ray Kim. The PDF, LaTeX source and accompanying mathematical text are licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The code and formal verification records use the repository’s [MIT license](../LICENSE).

PDF SHA-256 `ab7a2f1ed00d9a720ef83876611ddeecd8f694926f22bd61e5ba43d9b9998035`
