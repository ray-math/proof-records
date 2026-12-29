# Erdős Problem #1011, r = 5, n = 42: exact maximum 329 edges

Hoechang Ray Kim, 2026-12-26.

**Local standalone package verification completed 26 December 2026, 17:04 KST.**

For triangle-free graphs on 42 vertices with chromatic number at least five, the exact maximum is 329 edges, and the triangle-forcing threshold is 330. See [the mathematical report](report.md). Formal theorem: `erdos1011_exact_42`.

Our [December 24 report](https://github.com/ray-math/proof-records/blob/86dd7a8a47ae02f7576ea92118b7c4d2b22a4545/erdos1011-44-45/report.md) announced this numerical value without a completed Lean proof. Bitmatico independently reported the same value in a [computer-assisted result](https://doi.org/10.5281/zenodo.25613309) covering all orders $n\ge22$ ([review](https://www.erdosproblemaday.com/submission/z9t6gu)). This package supplies a separately developed explicit Lean kernel proof for order 42, using the Agrawal reduction and pricing certificates rather than Bitmatico’s search. No first-proof claim is made.

Lean source package: [lean/](lean/). Exact numeric statement and axiom check: [Verify.lean](Verify.lean). See the [reproduction instructions](report.md#reproduce-the-exact-published-result).

The final explicit and default builds, strict audit of 12,223 reachable local modules, and numeric theorem/axiom check all passed. See [final checks and output hashes](verification/final-checks.json). The package reuses 12,222 byte-identical source records and cloned verified build artifacts from the [order-43 package](https://github.com/ray-math/proof-records/tree/ba2ed6ab487bb9f8cbadfef1fd8754ea97de8ad3/erdos1011-43); it is a local incremental build, not independent clean-checkout reproduction. Only propext, Classical.choice, and Quot.sound are used by the two checked declarations.
