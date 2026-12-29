# Review Result 3: Axiom Check and grep Re-verification (Erdős #1011, n=44·45)

- Date checked: 2026-12-24
- Agent: Claude Code (re-verification by the agent that wrote `review-result-1.md`)
- Base commit: `ray-math/proof-records` `ad7c71d`
- Scope: grep and axiom check only. I did not read the batch modules and did not rebuild.
  I did not read `review-result-2.md`, and for `report.md` I searched and looked only at the axiom-related lines.

## Summary

| Item | Verdict |
|---|---|
| Is all dependency source present? | **Pass** |
| grep for `sorry`/`admit`/`native_decide`/new `axiom` | **Pass** |
| Is the `thresholds` definition the same as in Formal Conjectures? | **Pass** |
| Direct execution of `#print axioms` | **Could not be verified** (requires a full build, so not executed) |

## 1. Dependency source: pass

I followed only the import lines and computed the closure.

| Root | ProofLab modules | vendor modules | Missing modules |
|---|---|---|---|
| `Erdos1011Hard44` | 2,201 | 84 | 0 |
| `Erdos1011Branches4544` | 1,314 | 84 | 0 |

- 2,201 matches the number in the report. The 84 vendor modules are not included in this, so the total is 2,285.
- The two final files are byte-for-byte identical to the files at the time of the first review.
- This resolves the missing source of `review-result-1.md` 1-a.

## 2. grep: pass

I searched all 2,287 `*.lean` files.

- There are 4 lines where `sorry`, `admit`, `native_decide`, `axiom`, or `sorryAx` appears as a word.
  Three are comments or message strings, and one is a comment explaining why `native_decide` is not used
  (`ProofLab/Erdos1011Pricing.lean:22`). None is used in a proof or declaration.
- Other routes that could introduce axioms or compiler trust also have 0 hits: `bv_decide`,
  `decide +native`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`,
  `csimp`, `unsafe`, `skipKernelTC`, `addDecl`, `stop`, `exact?`, new `macro`/`elab`.
  (`ofReduceBool` appears only in the `Pricing.lean:22` comment above.)
- The computational checks use `decide +kernel`. No other option of `decide` is used.
- All `run_cmd` occurrences are calls to the vendor's `checkStandardAxioms`. This is a check that errors if there is an axiom beyond the standard three, so it adds no trust.

Note: the report's "0 grep hits" is, strictly speaking, "0 hits excluding comments and strings."

## 3. `thresholds` definition: pass

The definition at `vendor/erdos1011/Proof/Thresholds.lean:32` is character-for-character identical to the Formal Conjectures (commit
`5f2098d`) definition. The "could not be verified" from the first review is resolved, and the statements of the two theorems match the r=5, n=44·45 cases exactly.

## 4. Axioms

**Direct execution: could not be verified.** Running `#print axioms erdos1011_exact_44` and
`erdos1011_exact_45` requires building the entire closure. This was outside the specified scope, so I did not run it. The repo contains no build log or verbatim axiom output.

**What can be said from the source.** The closure is complete with nothing missing, and no syntax that adds axioms appears in the grep. Therefore, if this source builds without error under the pinned Lean·Mathlib 4.37.1, I judge that the output will not go beyond the standard three (propext, Classical.choice, Quot.sound). This is a judgment based on grep, not an execution result. I also did not verify this time that the build succeeds.

**Author's record.** Lines 161~164 of the report state that the axiom output came from a cloud build in which 1,736 batch modules were replaced with empty stubs, and that there is no record of obtaining the full build and the axiom output together on one machine. The point raised in the first review has been addressed.

## Overall verdict

In grep and source completeness, I found no problem that blocks publication. What remains is the execution record.
On a machine with the full build, recompile `Erdos1011Branches4544` and `Erdos1011Hard44` and keep the verbatim `#print axioms` output in the repo. Until then, the notice "the axiom output is the author's record and has not been independently reproduced" should be maintained.
