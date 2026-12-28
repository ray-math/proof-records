# Erdős Problem #1011: Exact five-color triangle-free edge threshold at order 41

**Ray ([ray-math](https://github.com/ray-math))**  
**Local Lean kernel proof checked 28 December 2026.**

**Abstract.** For triangle-free simple graphs on 41 vertices requiring at least five colors, the maximum number of edges is 311, equivalently the triangle-forcing threshold is 312. We present an independently developed Lean 4 formalization of the matching upper bound using the existing reduction, finite residual-graph classification and exact integer certificates. The lower bound is inherited from earlier work. Bitmatico's computer-assisted result covering this order was public before our completed proof. No priority claim is made.

## Exact result

Let $M_5(n)$ denote the maximum number of edges in a triangle-free graph on $n$ vertices with chromatic number at least five, and let $f_5(n)$ be the least edge count forcing a triangle among such graphs. Then

$$M_5(41)=311,\qquad f_5(41)=312.$$

In [the final Lean source](lean/ProofLab/Erdos1011N41ExactActual.lean), the unconditional theorem is

```lean
theorem ProofLab.Erdos1011N41.erdos1011_exact_41 :
    IsLeast (Erdos1011.thresholds 5 41) ((41 - 6)^2 / 4 + 6)
```

The numeric formulation at 312 is included in [Verify.lean](Verify.lean). The threshold set is defined in the vendored [Thresholds.lean](lean/vendor/erdos1011/Proof/Thresholds.lean). The IsLeast statement supplies both the upper bound and its sharpness, not just an inequality. This is a result for a single vertex count and color requirement in [Erdős Problem #1011](https://www.erdosproblems.com/1011); it is not a proof for arbitrary chromatic number.

## Mathematical proof outline

### Lower bound

The inherited construction starts with the 23-vertex, 71-edge graph obtained by applying Mycielski's construction twice to the five-cycle. In the Kitamura–Agrawal construction, two adjacent vertices of degrees 11 and 6 are duplicated into independent twin classes by adding 11 and 7 vertices, respectively. The resulting graph has 41 vertices and

$$71+11\cdot11+6\cdot7+11\cdot7=311$$

edges, is triangle-free and has chromatic number five. The construction is formalized in the vendored [Lower.lean](lean/vendor/erdos1011/Proof/Lower.lean).

### Upper bound

The Kitamura–Agrawal reduction considers a high-extremal graph and a maximum-degree-sum edge. Its residual graph has size 7 through 11. The known size-7 result and the size-11 degree-average argument leave residual sizes 8, 9 and 10. The edge and support-surplus budgets for order 41 are respectively 39, 55 and 71, because

$$\left\lfloor(41-s)^2/4\right\rfloor+q=311\quad \text{for } (s,q)\in\{(8,39),(9,55),(10,71)\}.$$

For each remaining size, the proof uses labelled graph classification, independence and odd-cycle constraints, support-family conditions, graph relabeling and exact integer infeasibility certificates. The computational optimizer discovers candidate coefficients; the Lean proof validates the coefficients and the relationship between the inequalities and the graph. No floating-point solver output is assumed as a theorem.

The final assembly uses these three unconditional branch proofs:

- [Size 8](lean/ProofLab/Erdos1011N41EightResidualBranch.lean): `erdos1011_eight_branch_41`.
- [Size 9](lean/ProofLab/Erdos1011N41NineResidualBranchActual.lean): `erdos1011_nine_branch_41_actual`.
- Size 10: `erdos1011_ten_branch_41_actual`, obtained by applying the [conditional dispatcher](lean/ProofLab/Erdos1011N41TenResidualBranchConditional.lean) to the last [unconditional pulled graph theorem](lean/ProofLab/Erdos1011N41GraphCaseS10A6L5StarPulled.lean).

The three proofs are composed by [the general exact-threshold assembly theorem](lean/ProofLab/Erdos1011Exact4046.lean). The final root has no remaining mathematical hypothesis.

### Example of the exact certificate mechanism

The last graph family, with residual size 10, a five-cycle, independence bound 6 and an exterior no-matching condition, illustrates why an ordinary numerical case count is not itself a theorem. For the encoded type `R255J229t3`, the [assembly](lean/ProofLab/Erdos1011N41S10A6L5StarR255J229T3Assembly.lean) asserts that no binary integer assignment satisfies `erdos1011LPRows 10 5 6 71 19 2 255 229 3`, together with the stated variable and row-index bounds. The first [leaf file](lean/ProofLab/Erdos1011N41S10A6L5StarR255J229T3Leaves0.lean) explicitly includes branch assumptions, nonnegative certificate weights and a kernel-checked decision. A [sparse row inclusion proof](lean/ProofLab/Erdos1011N41S10A6L5StarR255J229T3Sparse0.lean) connects the selected inequalities to the complete system; the binary tree handles every required split. The full type contains 186 leaves.

The working census had 753 ordinary types, of which 741 had actual ordinary certificates and 12 required context-sensitive arguments. Those context-sensitive proof paths are not silently discarded: the actual graph dispatchers apply the appropriate graph hypotheses. All 17 graph families and all three residual branch bounds were closed in the local proof. These counts describe the proof development; the decisive claim is the unconditional final Lean theorem.

## Verification and reproduction

The actual final local Lean invocation exited successfully on 28 December 2026 at 13:05 KST (04:05 UTC). The [verbatim root output](verification/final-root.log) lists exactly `propext`, `Classical.choice` and `Quot.sound` for both the unconditional size-10 bound and the exact threshold. The [verification receipt](verification/final-checks.json) records the published source and output hashes, the source-closure audit and numeric axiom audit.

The package has 38,970 reachable local Lean sources and 36 external direct imports. [Retained per-module receipts](verification/retained-module-receipts.json) bind 9,361 modules to successful recorded checks and matching source hashes; 6,066 other records are byte-identical to the previously published order-42 package. These counts are partial historical coverage, not a new all-module build log.

The local proof was checked incrementally using the previously built dependency artifacts and newly checked certificate modules. **This is not a recorded standalone Lake build, clean checkout reproduction, external review, or whole-repository CI pass.** The complete reachable source package and pinned toolchain are provided to make independent reproduction possible. An exact root check is not the same as a claim that an outside reviewer has audited the formal statement or mathematical interpretation.

### Reproduce the exact published result

Install the Lean version pinned in the package through elan. From this directory use:

```sh
cd lean
lake exe cache get
python3 check_proof_sources.py
lake --log-level=error build +ProofLab.Erdos1011N41ExactActual
lake env lean ../Verify.lean
```

The optional matching Mathlib cache accelerates third-party dependency installation. The source audit checks hashes, exact import closure and forbidden source constructs. The explicit build and the independent numeric theorem check are the reproduction instructions, not a claim that the above entire sequence was rerun from a new package. The local recorded root and numeric check used real existing compiled dependencies. A reader can independently run the commands against this snapshot.

## Attribution and scope

- Kenta Kitamura, [erdos-1011-lean](https://github.com/KitaKen1/erdos-1011-lean), and Prabhav Agrawal, [erdos-1011-five-colour](https://github.com/prabhavag/erdos-1011-five-colour), supplied foundational reductions, constructions and theorems for larger orders. The vendored Apache-2.0 license and [notice](lean/vendor/erdos1011/NOTICE) preserve provenance.
- Our earlier [44/45 report](../erdos1011-44-45/report.md), DOI [10.5281/zenodo.25587089](https://doi.org/10.5281/zenodo.25587089), and [order-43](../erdos1011-43/report.md) and [order-42](../erdos1011-42/report.md) formalization records are separate publications. The earlier DOI does not identify this new record.
- Bitmatico's [computer-assisted five-color result](https://doi.org/10.5281/zenodo.25613309) appeared on 24 December 2026 and covers order 41 ([review](https://www.erdosproblemaday.com/submission/z9t6gu)). The contribution of this record is an independently developed explicit Lean formalization, not mathematical priority or a new bound relative to that result.

This work was assisted by OpenAI AI tools. No priority or independent-review claim is made. This order-specific result does not establish the whole Erdős problem.
