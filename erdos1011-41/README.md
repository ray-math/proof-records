# Erdős Problem #1011, r = 5, n = 41: exact maximum 311 edges

Hoechang Ray Kim, 2026-12-28.

**Local Lean kernel check completed 28 December 2026.**

For triangle-free graphs on 41 vertices with chromatic number at least five, the exact maximum is 311 edges, and the triangle-forcing threshold is 312. See [the mathematical report](report.md) and [the final formal statement](lean/ProofLab/Erdos1011N41ExactActual.lean).

The [prior computer-assisted result](https://doi.org/10.5281/zenodo.25613309) of Bitmatico covers this order. This record provides an independently developed Lean formalization with no first-proof claim.

- [Lean sources](lean/)
- [Numeric statement and axiom verification](Verify.lean)
- [Local verification record and limitations](verification/final-checks.json)
- [Reproduction instructions](report.md#reproduce-the-exact-published-result)

The actual final root and its required branch proofs checked locally, with only the three standard axioms. No standalone clean-checkout build or third-party review is asserted.
