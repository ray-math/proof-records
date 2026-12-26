# Erdős Problem #1011: Exact five-color triangle-free edge threshold at order 43

**Ray ([ray-math](https://github.com/ray-math))**  
**Kernel proof checked locally on 25 December 2026; standalone package verification completed on 26 December 2026.**

**Abstract.** For triangle-free graphs of order 43 and chromatic number at least five, we determine the exact maximum edge count 347, or equivalently the triangle-forcing threshold 348. The lower-bound construction is inherited from prior work; our contribution is an independently developed Lean 4 proof of the matching upper bound, using finite residual-graph analysis and exact certificates. A prior computer-assisted claim covering this order appeared publicly before our final kernel check; see the attribution and scope sections. The verification section distinguishes local kernel checking, standalone-package reproducibility and independent reproduction.

**Keywords:** Erdős Problem #1011; triangle-free graphs; chromatic number; extremal graph theory; five colors; Lean 4; formal proof; exact certificates.

## Result

Let $M_5(n)$ be the largest edge count of a triangle-free graph on $n$ vertices with chromatic number at least five, and let $f_5(n)$ be the least number of edges that forces a triangle in such a chromatic class. For $n=43$, the result is

$$M_5(43)=347,\qquad f_5(43)=348.$$

The maximum-edge value agrees with $\lfloor (n-6)^2/4\rfloor+5$; the forcing threshold is one larger, $\lfloor (n-6)^2/4\rfloor+6$. The result is a finite-order partial resolution of [Erdős Problem #1011](https://www.erdosproblems.com/1011), not a resolution for arbitrary $n$ or chromatic number.

## Formal statement

In [`ProofLab/Erdos1011Exact43.lean`](lean/ProofLab/Erdos1011Exact43.lean):

```lean
theorem erdos1011_exact_43 :
    IsLeast (Erdos1011.thresholds 5 43) ((43 - 6)^2/4 + 6)
```

Here `Erdos1011.thresholds` is the set of edge thresholds that force a triangle for a graph on `Fin n` with chromatic number at least `r`; its definition is in `vendor/erdos1011/Proof/Thresholds.lean`, taken from Formal Conjectures. The `IsLeast` statement includes both the upper bound and the sharpness requirement. Concretely, every simple graph on exactly 43 vertices with at least 348 edges and chromatic number at least five contains a triangle; a triangle-free graph on 43 vertices with 347 edges and chromatic number at least five also exists. The edge maximum and forcing threshold must not be conflated.

## Proof outline

**Known lower bound.** The Kitamura–Agrawal construction uses a 23-vertex, 71-edge graph obtained by applying Mycielski's construction twice to the five-cycle. Two adjacent vertices of degrees 11 and 6 are duplicated as independent twins. Adding 12 and 8 twins respectively gives 43 vertices and $71+11\cdot 12+6\cdot 8+12\cdot 8=347$ edges, while preserving triangle-freeness and chromatic number five. This construction and the equivalence between the extremal upper bound and the least threshold are already formalized in the vendored `Lower.lean`.

**Upper bound (our formalization at this order).** We use Kitamura and Agrawal's reduction to a high-extremal graph with a maximum-degree-sum edge and a residual graph of size 7 through 11. Size 7 follows from the vendored theorem; size 11 is eliminated by a degree-average inequality. The outstanding residual sizes 8, 9 and 10 require bounds on the sum of the residual edge count and support-family surplus. The shared order-42/43 proof gives the respective budgets 40, 57 and 73, via labelled graph case analysis, coloring/rainbow and coverage conditions, pricing checks, and exact rational/integer Farkas certificates. Each certificate is interpreted as a Lean proof of the required implication, not as a trusted floating-point solver result. The actual branch theorems `erdos1011_eight_branch_43`, `erdos1011_nine_branch_43`, `erdos1011_ten_branch_43` discharge the three hypotheses of `Erdos1011.Five.exact_40_46_of_branches_8_9_10`. The final theorem has no remaining mathematical premises.

### One explicit certificate

For a residual graph $K$ of size 8, the reduction gives an upper bound of $\lfloor(43-8)^2/4\rfloor+e(K)+\operatorname{supportSurplus}(A,B)$, where $A$ and $B$ describe the distinct nonempty residual neighborhoods on the two sides of the chosen edge. The first term is 306, leaving an allowance of 41 up to 347; the common proof actually establishes the stronger allowance 40 (also needed at order 42). The precise bound is stated in [the residual-branch bridge](lean/ProofLab/Erdos1011ActualRichBranchCompact.lean). For the five-cycle case, assuming $e(K)+\operatorname{supportSurplus}(A,B)>40$, [the labelled graph theorem](lean/ProofLab/Erdos1011GraphCaseS8L5Conditional.lean) extracts a tight package and either rules out its type by a pricing bound or transports the package to a certified representative by a permutation. This transport preserves triangle-freeness, the edge count, independent supports and the surplus. The [type dispatch](lean/ProofLab/Erdos1011S8L5TypeDispatchConditional.lean) and [remaining-case dispatch](lean/ProofLab/Erdos1011S8L5MissingDispatch.lean) close the surviving cases; no assumption is made that an arbitrary sampled representative suffices.

For example, the remaining ordinary type with encoded parameters $(109,37,2)$ uses the linear inequalities generated by `erdos1011LPRows 8 5 5 40 13 0 109 37 2`. The [literal sparse row file](lean/ProofLab/Erdos1011SparseS8L5KeyR109J37T2R109J37T2Sparse0.lean) identifies 25 rows from the 1,003-row model, with a Lean equality certifying their origin. The [certificate](lean/ProofLab/Erdos1011SparseS8L5KeyR109J37T2R109J37T2Leaves0.lean) assigns nonnegative integer weights to those 25 upper inequalities and weight 1 to each of the two lower bounds $-x_{182}\le0$ and $-x_{308}\le0$ (zero-based indices). Their weighted sum cancels every coefficient and yields $0\le-5$. The generic [Farkas checker and soundness theorem](lean/ProofLab/Erdos1011FarkasTree.lean) verify this contradiction, and the [sparse-row inclusion lemma](lean/ProofLab/Erdos1011PricingLPSparse.lean) transfers it to the full system. Thus the numerical optimization is only a way to discover the weights; the infeasibility claim follows from exact integer arithmetic and the proved semantic connection. The [assembly theorem](lean/ProofLab/Erdos1011SparseS8L5KeyR109J37T2R109J37T2Assembly.lean) supplies the corresponding case to the dispatch. This is one explicit example of the method, not a replacement for the other certificate cases.

## Verification and reproduction

On 26 December 2026 at 16:16:11 KST (07:16:11 UTC), the standalone package passed all four local checks. The preceding six bounded build rounds covered all 12,223 reachable local source targets in 4,716 successful actual Lake calls (2,197 + 1,348 + 831 + 2,804 + 3,389 + 1,654 targets). See the [extracted per-call build coverage](verification/build-coverage.json), which includes valid cached artifacts and excludes failed retries. The final explicit theorem target and default library completed in 31,213 and 31,216 Lake jobs, respectively; the source audit found 36 external direct imports, zero forbidden matches, and zero missing or extra Lean sources. The [final check record](verification/final-checks.json) records configuration and output hashes, command exit statuses and measured durations; the verbatim outputs are [explicit target](verification/final-target.log), [default build](verification/final-default.log), [source audit](verification/final-source.log), and [numeric theorem and axioms](verification/final-verify.log).

The local targeted kernel verification completed on 25 December 2026; the theorem's axiom print contained only `propext`, `Classical.choice`, and `Quot.sound`. Lean is pinned to `leanprover/lean4:v4.37.1`; Mathlib is pinned by the actual Lake manifest to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. This shared proof also checks the separate order-42 result. The scoped publication package excludes unrelated private-repository modules; the private repository's old namespace/import style-policy checks failed and are not represented as passing. A local cached build, even with actual Lean elaboration, is not independent clean-checkout reproduction or peer review.

The original standalone build encountered a Lake build-metadata formatting failure (stack overflow while serializing recursively repeated module-header warnings). The isolated release configuration adds the documented Lake setting `allowNonModules = true`, which opts out of this particular module-header warning, without changing any Lean source, theorem, import, or kernel checking behavior. The earlier successful build receipts used byte-identical proof sources; the release configuration and final build and axiom receipts are checked together. The original failed diagnostics were retained. This is not a claim that the legacy namespace/import style policy passed.

### Reproduce the exact published result

The source package is under [`lean/`](lean/); [`Verify.lean`](Verify.lean) is outside that directory so the source-closure audit checks exactly the manifested proof sources. Start from a checkout of this publication commit, install the pinned Lean toolchain through elan, and run the following from the publication directory. Downloading the matching Mathlib cache is optional; it accelerates dependency setup but does not replace checking these project theorem targets.

```sh
cd lean
lake exe cache get
python3 check_proof_sources.py
lake --log-level=error build +ProofLab.Erdos1011Exact43
lake --log-level=error build
lake env lean ../Verify.lean
```

The source audit checks the complete local import closure and the SHA-256 digest of each source against the manifest, including the vendored modules. The final command checks the explicit numeric statement and prints the axioms of both the original and numeric theorems. Both should list only `propext`, `Classical.choice`, and `Quot.sound`. The intended evidence is the exit status and actual output of these commands from a single source snapshot and environment, not a combination of successful runs from unrelated snapshots. The actual final runs on macOS 27.2.1 (arm64), with four Lean threads, took 909.1 s for the explicit target, 926.7 s for the default build, 13.3 s for the source audit and 3.5 s for the numeric and axiom check; all exited with code 0. The configuration, source manifest and Verify file are hash-pinned in the [final check record](verification/final-checks.json) and match the published bytes. For the public reproduction command the same Verify file is referenced by a relative path.

### Scope and limitations

This independently developed formal proof does not claim priority for the mathematical value; Bitmatico’s public computer-assisted proof claim covers this and other orders. This is a locally verified formal proof, not a claim of completed third-party clean-checkout reproduction. A reproducible source package, pinned dependencies, exact statements, and recorded output allow an independent reader to test the claim without trusting a prose summary. An independent reader must additionally check that the Lean definitions express the intended mathematical problem; source availability and successful local verification alone are not peer review.

For priority, the public version and dated search record are separate evidence from mathematical validity. A targeted search on 26 December 2026 (16:29 KST; 07:29 UTC) reconfirmed the overlapping Bitmatico claim, the existing order-46 formal proof, and the order-at-least-47 theorem. We checked [Erdős Problem a Day](https://www.erdosproblemaday.com/problem/1011) (four listed submissions), the [Bitmatico DOI record](https://doi.org/10.5281/zenodo.25613309), [Agrawal’s maintained catalog](https://github.com/prabhavag/formal-maths/blob/main/CONTENTS.md), and the [Palomar public RSS feed](https://data.palomar-registry.org/feed.xml) (200 entries, 25 December 04:43:53–20:15:34 UTC; the relevant item was Martini’s order-46/47 version 2). Targeted web searches and the static [erdosproblems.ai problem page](https://erdosproblems.ai/problems/1011) did not identify another completed Lean proof for this order. The latter page’s proof-claim list is dynamic; the RSS check is bounded and not a full registry search; erdosproblems.com itself was not accessed. This search does not establish priority or exhaust all unpublished or public work. The earlier order-44/45 DOI does not identify this new order-specific record.

## Attribution and prior work

- Kenta Kitamura, [erdos-1011-lean](https://github.com/KitaKen1/erdos-1011-lean), prior reduction and orders at least 80.
- Prabhav Agrawal, [erdos-1011-five-colour](https://github.com/prabhavag/erdos-1011-five-colour) and maintained [formal-maths](https://github.com/prabhavag/formal-maths), orders at least 47 and lower-bound construction. Vendor provenance is retained in `vendor/erdos1011/NOTICE`.
- Formal Conjectures authors, [Erdős Problem #1011 statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1011.lean).
- [Previous order-44/45 record](https://github.com/ray-math/proof-records/tree/main/erdos1011-44-45); DOI [10.5281/zenodo.25587089](https://doi.org/10.5281/zenodo.25587089) is the prior record, not a DOI for this proof.
- [Martini's order-46 result](https://github.com/rolottr/erdos-1011-five-colour-46) is separate prior work. The [Palomar version 2 registry entry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000135&version=2) specifically records the unconditional order-46 theorem with the pinned order-47 bridge. Its [Erdős Problem a Day review](https://www.erdosproblemaday.com/submission/ppernv) audited the recorded CI build and axiom outputs but did not rebuild it or independently check the order-47 argument.
- Bitmatico, [Erdős Problem 1011 for five colours: the exact triangle threshold for every n](https://doi.org/10.5281/zenodo.25613309), publicly registered 24 December 2026 at 20:05:57 UTC ([DataCite record](https://api.datacite.org/dois/10.5281/zenodo.25613309)). It claims $f_5(n)=\max(\lfloor(n-6)^2/4\rfloor+6,\lfloor(n-7)^2/4\rfloor+17)$ for $n\ge22$, including the present order, with an exhaustive computer-assisted upper bound and no Lean proof. The [December 25 review](https://www.erdosproblemaday.com/submission/z9t6gu) reran the available package, inspected specified reduction steps, and marked it VERIFIED, with explicit limitations: it did not audit the branch-and-bound source or run several auxiliary programs, and reported no proof certificate or Lean formalization. Our earlier [December 24 report](https://github.com/ray-math/proof-records/blob/86dd7a8a47ae02f7576ea92118b7c4d2b22a4545/erdos1011-44-45/report.md) listed $M_5(43)=347$ as claimed rather than established; the separate Bitmatico result was made public before our completed Lean proof. This formalization uses the Agrawal reduction and separately developed pricing certificates, not Bitmatico’s search. We do not claim priority for the exact numerical value or adjudicate the validity of its full result. Our contribution here is the explicit kernel-checkable proof with the stated definitions and axioms.

This research and Lean formalization were assisted by OpenAI AI tools. No priority or independent-review claim is made beyond the documented public record and verification evidence.
