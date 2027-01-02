# Symmetric 2-plex partitions for abelian groups with elementary abelian Sylow 2-subgroups

Hoechang Ray Kim, 2027-01-02.

**Preprint v1** · [PDF, 7 pages](symmetric-plexes.pdf) · [LaTeX source](symmetric-plexes.tex) · [Lean sources](lean/) · [Verification record](lean/verification/report.json)

## Dividing an addition table

Take a finite abelian group $G$ and its addition table, in which the cell $(x,y)$ contains $x+y$. A *symmetric 2-plex* is a set of cells, closed under transposition, with exactly two cells in each row, in each column and with each symbol. Can the whole table be partitioned into symmetric 2-plexes?

[Cavenagh and Wanless](https://arxiv.org/abs/2612.50637v1) conjecture that for even order this is always possible, except for the elementary abelian 2-groups of order at least four and the cyclic groups of orders 4, 6 and 8.

**Theorem.** If the Sylow 2-subgroup of $G$ is elementary abelian of order at least four and $G$ is not a 2-group, then the addition table of $G$ has a partition into symmetric 2-plexes.

The proof colours a narrow band around the block diagonal by repeating a few small tables and fills the rest with transversals. All nine tables are printed in the paper and can be checked by hand.

## Scope and prior work

**What is new.** If $|G|$ is divisible by 3, 5 or 7, the theorem already follows from the examples and Lemmas 24 and 25 of [Cavenagh and Wanless](https://arxiv.org/abs/2612.50637v1). The new cases are those in which every odd prime factor of $|G|$ is at least 11. The smallest is $\mathbb Z_2\times\mathbb Z_{22}$, of order 44.

- [Kelvin Research](https://github.com/blakestone-x/math/tree/1390e1357fbf21833d3f692bb8c21c24495ad36a/Combinatorics/Kelvin-Cavenagh-Wanless-Noncyclic-Nonelementary-Sylow2-Symmetric-Two-Plex-Partitions-20270101) gives a proof when the Sylow 2-subgroup is neither cyclic nor elementary abelian. It uses a different method, and nothing here depends on it.
- [Huang, Wang, Feng and Liu](https://arxiv.org/abs/2612.48446v1) determine the cyclic groups that have a skew starter. By a theorem of Cavenagh and Wanless this settles part of the case of a cyclic Sylow 2-subgroup, which is not treated here.

The literature check on 2 January 2027 covered arXiv, the web, and public GitHub code, issues and pull requests. No other proof of the new cases was found there. An unindexed proof may exist, and no priority claim is made.

**No human mathematician has reviewed the proof or the correspondence between the formal and the informal statement.** The preprint has not undergone peer review.

## What the computer checked

[`symmetric_plexes_elementary_sylow`](lean/ProofLab/Claims.lean) is the theorem in Lean 4 with mathlib. Its hypotheses are that 4 divides $|G|$, that $4x=0$ implies $2x=0$, and that $2x\neq0$ for some $x$. That these say the same as the hypotheses above is a standard fact which Lean does not check here.

| Paper | Lean |
|---|---|
| Lemma 2 | [`T_row`, `T_sym`](lean/ProofLab/SymmPlex/Basic.lean) |
| Lemmas 3 and 4 | [`SP.odd`, `SP.klein`](lean/ProofLab/SymmPlex/Extend.lean) |
| Conditions (1) and (2), Proposition 5 | [`Cert.row`, `Cert.sym`, `Cert.sp`](lean/ProofLab/SymmPlex/Band.lean) |
| The nine tables | [`cert2`, `cert3`](lean/ProofLab/SymmPlex/Tables.lean) |
| Theorem 1 | [`main`](lean/ProofLab/SymmPlex/Main.lean) |

The [recorded run](lean/verification/report.json) built the package on one Linux machine with mathlib compiled from source. The axiom audit covered 8 modules and 203 declarations and found only the three standard Lean axioms. Both `con-leche` and `con-ron` accepted the proof against the separately compiled [statement](lean/verification/Challenge.lean). The two tools share the machine and the Lean installation. The package has not been rebuilt independently elsewhere.

Separately, [check_partitions.py](scripts/check_partitions.py) reads the tables from the LaTeX source, compares them with the Lean numerals, and builds 27 complete partitions as the paper describes. It counts their rows, columns and symbols from the definition.

## Reproduction

The program needs only Python 3.

```sh
python3 scripts/check_partitions.py
```

For the Lean check use the [pinned toolchain](lean/lean-toolchain), mathlib 4.37.1, Python 3 and GNU `sha256sum`.

```sh
cd lean
lake exe cache get
python3 verification/check.py
```

The [script](lean/verification/check.py) checks the [reference hashes](lean/verification/reference.sha256), builds the package with its axiom audit, compiles the [statement with a blank proof](lean/verification/Challenge.lean) separately, and compares the two with `con-leche` and `con-ron`. To typeset the paper, run `pdflatex symmetric-plexes.tex` twice in this directory.

## Use of AI

The construction, the computer search for the tables, the proof, the Lean formalization, the literature search and the text were produced by an AI system, Claude Code (Anthropic). A separate instance of the same system reviewed the draft. This does not constitute peer review.

## Citation and license

Hoechang Ray Kim (2027). *Symmetric 2-plex partitions for abelian groups with elementary abelian Sylow 2-subgroups*. Preprint, version 1. https://github.com/ray-math/proof-records/tree/main/symmetric-plexes

© 2027 Hoechang Ray Kim. The PDF, LaTeX source and accompanying mathematical text are licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The code and verification records use the repository's [MIT license](../LICENSE).

PDF SHA-256 `4cfc2770e7dbe9bbb97ed9868154f6316be53c1768b1886901b556fa66db8462`
