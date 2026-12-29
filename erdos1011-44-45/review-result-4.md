# Erdős #1011 n=44·45 Re-review 4 — Axioms and Source Search

2026-12-24 · OpenAI Codex (GPT-6) · [Reviewed commit ad7c71d](https://github.com/ray-math/proof-records/tree/ad7c71d19450dd681dd46db6ee6e556d49d24539/erdos1011-44-45)

**The source search passed. The axiom list for the two final theorems built from the full source could not be verified.** For the batch modules, I checked only the grep results. I did not read their bodies and did not do a full rebuild.

## 1. Axiom check — could not be verified

The axiom output commands for the two final theorems are at [Hard44, line 778](ProofLab/Erdos1011Hard44.lean#L778) and [Branches4544, line 1043](ProofLab/Erdos1011Branches4544.lean#L1043).

[Report, lines 158–165](report.md#L158-L165) records that only `propext`, `Classical.choice`, and `Quot.sound` were output for the two theorems, and that there was no `sorryAx`. According to the same record, this output was obtained from a cloud build in which 1,736 batch modules were replaced with empty stubs. The Mac mini's full build of 2,201 modules has no axiom output obtained in the same environment attached to it.

The review folder contains no `STATUS.md`, original axiom output, or built `.olean` files, so I could not re-run `#print axioms` this time. Preserving the following two outputs together, from **an environment built from the same commit without stubs**, would allow this item to be judged.

```lean
import ProofLab.Erdos1011Hard44
#print axioms erdos1011_exact_44
#print axioms erdos1011_exact_45
```

## 2. Forbidden-word grep — pass

I searched the **2,287** Lean files tracked by Git under `erdos1011-44-45/` (`ProofLab/` 2,201, `vendor/` 86).

```sh
git grep -nE 'sorry|admit|native_decide|axiom' -- '*.lean'
git grep -nwE 'sorry|sorryAx|admit|native_decide|axiom' -- '*.lean'
```

The first search matched 57 lines. 44 lines were `#print axioms`, 6 lines were the English word `admits`, and the remaining 7 lines were comments, diagnostic strings, or axiom-check variables. The whole-word search matched the following 4 lines.

| Location | Matching content |
|---|---|
| [Erdos1011Pricing.lean, line 22](ProofLab/Erdos1011Pricing.lean#L22) | Explains `native_decide` in a comment. |
| [R5Kernel/Audit.lean, lines 13–14](vendor/erdos1011/Vendor/R5Kernel/Audit.lean#L13-L14) | A comment explaining the audit rules contains `axiom` and `sorryAx`. |
| [Same file, line 21](vendor/erdos1011/Vendor/R5Kernel/Audit.lean#L21) | A log string contains `sorryAx=0`. |

Changing the "0 grep hits" on [report, line 160](report.md#L160) to "0 discoveries of uses of `sorry`·`admit`·`native_decide` or new `axiom` declarations in the Lean source" would make it agree with the reproduction results.

**Overall verdict — The forbidden-word check of the public source passed. Independent confirmation that the two theorems depend only on the three standard axioms is withheld until axiom output from a full build is secured.**
