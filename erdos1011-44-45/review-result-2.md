# Erdős #1011, n=44·45 Independent Review 2

2026-12-24 · OpenAI Codex (GPT-6) · `ray-math/proof-lab` commit `29564d40fc3ca45a542ea52651c0bbd33ab85df8`

I applied the reduced scope from [line 136 onward of the request](review-request-44-45.md#L136). Line numbers below refer to the [manuscript reviewed](erdos1011-44-45.md). I did not read other review results, the batch/generated modules, or the vendor code, and I did not do a full rebuild.

**Key judgment** — The two final statements and the numbers agree. What can be independently verified from the repository is narrower than the report's claims of machine verification and reproducibility.

## 1. Report as a whole — problems found

Lines 153–169 of the report present the build record for 2,201 modules and write that anyone can build and check it. The reviewed commit contains only the two final files under `ProofLab/Erdos1011*.lean`. The `vendor/erdos1011/` of lines 89–90 and the `scripts/erdos1011/build_closure_parallel.py` of line 181 are also missing. A reader given only this commit cannot run the same check. It should be stated explicitly that this is a record obtained in the author's separate environment, and the version of, and means of access to, the source bundle needed for reproduction should be given. This point does not judge whether the author's build succeeded.

## 2. Final statements and numbers — pass

| Location | Set in the statement | Minimum threshold T | Maximum edge count T−1 |
|---|---|---:|---:|
| [Hard44, lines 771–772](../ProofLab/Erdos1011Hard44.lean#L771) | `Erdos1011.thresholds 5 44` | ⌊38²/4⌋+6 = 367 | 366 |
| [Branches4544, lines 1024–1025](../ProofLab/Erdos1011Branches4544.lean#L1024) | `Erdos1011.thresholds 5 45` | ⌊39²/4⌋+6 = 386 | 385 |

The two declarations agree with lines 16–28 of the report, and the statements have no hypothesis arguments. The final declaration name for 44 is `erdos1011_exact_44`. How intermediate assumptions are discharged inside the proof is outside the review scope.

**Identity of the definition — could not be verified.** [Formal Conjectures 1011.lean, lines 42–44](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1011.lean#L42-L44) defines it to say that if a simple graph on n vertices has at least m edges and χ ≥ r, then it contains a triangle. Under this definition, if T is minimal, then T−1 is not a threshold, so a triangle-free counterexample with χ ≥ 5 has at least T−1 edges. At T a triangle is forced, so that edge count is exactly T−1. Searching this repository's Lean source for `thresholds` yields only 3 lines where it is used. The agreement of the definition claimed on line 19 of the report cannot be compared character by character.

## 3. Source search — problems found

I ran `git grep -nE 'sorry|admit|native_decide|axiom' -- '*.lean'` on the 22 tracked Lean files. A total of 19 lines matched.

- The 9 lines in the two final files are all `#print axioms` (Branches4544 lines 1040–1044, Hard44 lines 775–778). Searching for the four terms as whole words gives 0 hits in the two files.
- `Audit.lean` lines 11–13 and 37, and `theorems/Example.lean` line 3, are explanatory or diagnostic strings.
- There are actual occurrences of `sorry` in `theorems/Letac247Defect.lean` line 9, `Letac247Long.lean` line 6, `Letac247Lower.lean` line 7, `Letac247Short.lean` line 6, and `Letac247Upper.lean` line 7. There is no evidence that these five are included among the axioms for #1011.

The "0 grep hits" on line 160 of the report is not correct for the repository as a whole. The range of files checked should be stated explicitly. For the missing generated modules and vendor source, this **could not be verified**.

## 4. Axioms — could not be verified

[STATUS.md, line 240](../STATUS.md#L240) records that the 2,201/2,201 build was completed on the Mac mini, and that the axioms of the two theorems were confirmed in a cloud build to be only `propext`, `Classical.choice`, and `Quot.sound`. This agrees with lines 158–160 of the report. The output commands for the two final theorems are at Hard44 line 778 and Branches4544 line 1043, respectively. This checkout has no compiled `.olean` files and lacks the necessary dependency source, so I could not obtain the output independently. The absence of `sorryAx` was also confirmed only from the record.

## 5. Prior public records for n=44·45 — could not be verified

Direct access to [Erdős Problem a Day](https://www.erdosproblemaday.com/submission/st3vwc), [Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000135&version=1), and [erdosproblems](https://www.erdosproblems.com/1011) was all blocked with 403 by the proxy. I found no record settling the two values in the following public materials.

| Material compared | Search scope and limitations |
|---|---|
| [Erdős Problem a Day verification materials](https://github.com/pw/erdosproblemaday-verification/tree/d8d9d8470e4bd139e356617a208921f3cd397b0c/1011) | Searched GitHub for `path:1011/` together with 44 and 45 separately. The matching paths were only r=4 materials. Submissions not included there cannot be checked. |
| [Palomar daily snapshot](https://github.com/2404589803/palomar-registry-daily/blob/7152bd773c2b062fe39f1b5ab60b30c8baad9587/data/latest.json) | From the 4,011 entries collected on December 23 at 08:43 UTC, I narrowed down candidates from titles, abstracts, formalizations, and sources using 1011, triangle-free, chromatic, colour, triangle threshold, etc., and checked 44·45 and the related edge counts. The #1011-related entries were for n ≥ 47. Registrations after that are not included. |
| [erdosproblems community DB, lines 19233–19249](https://github.com/teorth/erdosproblems/blob/8ab563c18716080451da6900f0b2dc22d0f805b0/data/problems.yaml#L19233-L19249) | From the overall status of #1011 and the number of forum posts alone, one cannot tell whether individual orders are resolved. I could not check the forum bodies. |

**Absence in search results is not a proof that no prior record exists.** The novelty judgment on lines 58–64 of the report cannot be established independently.

## 6. Overstatement of scope — problems found

- **Pass** — Lines 70–83 of the report distinguish the incomplete theorem assembly for n=40, the computational-certificate stage for 41–43, and the unresolved status of 25–39. The 97·106·116 for 25–27 are also marked as lower bounds. Lines 49–55 explicitly reserve priority for n=46. This is a judgment on the manuscript's wording.
- **Problems found** — "5-chromatic" on line 1 ordinarily means χ = 5. The condition treated on lines 10–12 and in the theorems is χ ≥ 5. The phrase for "5-coloring graph" on line 33 also reads as meaning colorable with 5 colors. It would be more accurate to unify the title and body as "graphs whose chromatic number is at least 5."
- The n=46 result introduced conditionally on lines 52–53 is written in the table on line 76 as an equality alone. The table should also state "combining Martini's conditional result with the n=47 theorem," so that the assumption is visible even when reading the table alone.

**Overall verdict — Publication of the current manuscript as a new result whose independent verification is complete should be withheld. If it is published as a preliminary record, it should state that these are build and axiom records from the author's environment, and should make explicit the missing dependency source and the limits of independent re-verification and novelty checking.**
