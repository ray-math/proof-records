# Review Result 1: Erdős #1011, n=44·45

- Date checked: 2026-12-24
- Agent: Claude Code (Agent 1)
- Commit reviewed: `2756274` (proof files unchanged since `20e4561`)
- Scope: the 6 items in the "token-saving review scope" of `paper/review-request-44-45.md`.
  I did not read the batch modules or the vendor code, and I did not do a full rebuild.
- `review-result-2.md` was not in this commit, and I did not look at it.

## Summary

| # | Item | Verdict |
|---|---|---|
| 1 | Report as a whole | **Problems found** |
| 2 | Final theorem statements and the `thresholds` definition | Statements and numbers **pass**; agreement of the definition **could not be verified** |
| 3 | Forbidden-token grep | The two files present in the repo **pass**; the remaining source **could not be verified** |
| 4 | Axioms | **Could not be verified** (only the author's record exists) |
| 5 | Novelty (whether n=44·45 are already on record) | Palomar **passes** (no record); the other two sites **could not be verified** (inaccessible) |
| 6 | Overstatement of scope | n=25~39, 41~43, 46 **pass**. The build-completion record for n=40 and the claim that n=44·45 can be checked by "anyone building it" are **problems** |

The biggest problem: **the source the proof depends on is not in the repo.** This is not a mathematical error I found, but with the repo as it stands, a third party cannot verify the two theorems.

## 1. Report: problems found

**1-a. Missing dependency source (a problem that blocks publication).** The only tracked #1011 Lean files are
`ProofLab/Erdos1011Branches4544.lean` and `ProofLab/Erdos1011Hard44.lean`.
Of the 14 modules the two files import directly, 13 are missing. The only one present is Branches4544, called by Hard44. They are not in other remote branches or past commits either.

- Missing direct imports: `Erdos1011UniverseJunction`, `U8L5Q31Hit`, `U8L5Q32Common`,
  `U8L5Q31ACommon`, `U8L5Q31BCommon`, `U10L5Ext6Common`, `U10L9Common`,
  `U10L7Q58Complete`, `U10L5Q62Complete`, `U10L5Q57Complete`, `U10L7Q58Common`,
  `U10L5Q62Common`, `U10L5Q57Common` (all `ProofLab.Erdos1011…`)
- The `vendor/erdos1011/` mentioned on line 90 of the report (including license and attribution notices) is also missing.

**1-b. The reproduction commands in Section 6 cannot work.**

- Line 180, `lake build ProofModules`: this target is not in `lakefile.toml`.
- Line 181, `scripts/erdos1011/build_closure_parallel.py`, and lines 191~193,
  `constructions.py`, `pricing45.py`, `pricing44.py`: `scripts/erdos1011/` does not exist.

**1-c. The description of CI does not match the facts (lines 168~169).** It says CI "was not uploaded, so automatic verification does not run," but `.github/workflows/ci.yml` is in the repo and does run.
The runs for main's `20e4561`, `d96d9b9`, and `37b6960` all **failed**.
The cause in the run I inspected, `51489717957` (`37b6960`), is `check_sources.py`.

- The two files are not imported from `ProofLab.lean`, so they are left out of the build
- The declarations in the two files lie outside `namespace ProofLab…`

It stopped at this stage and skipped the Lean build. The same failure occurs locally, and
`gen_status.py --check` also fails. Rule 1 of `AGENTS.md` forbids calling anything that has not passed this check "Lean-verified."

**1-d. Conflict with repo rules.** The two theorems are not in `ProofLab/Claims.lean`.
This conflicts with `AGENTS.md` rule 2 (status claims go only in Claims) and rule 10 (papers may use only `proved` entries from Claims).

**1-e. Parts with no problem.** The +1 conversion for 367/386 and 366/385, and the allowance table (lines 107~108), match the values I computed directly.

## 2. Theorem statements: pass / agreement of the definition: could not be verified

- `erdos1011_exact_45` (Branches4544, line 1024):
  `IsLeast (Erdos1011.thresholds 5 45) ((45 - 6) ^ 2 / 4 + 6)`, value 386.
- `erdos1011_exact_44` (Hard44, line 771):
  `IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6)`, value 367.
- Neither statement has any hypothesis. For n=44, the conditional `erdos1011_exact_44_of_hard` is closed by feeding in
  `erdos1011_tenHard44`, and this term is also declared without hypotheses.
- The `thresholds` definition is **not** in the repo. So the claim on line 23 of the report, "uses the Formal Conjectures definition as is," cannot be verified.
- The Formal Conjectures definition (commit `5f2098d`,
  `FormalConjectures/ErdosProblems/1011.lean`) is as follows.

  ```lean
  def thresholds (r n : ℕ) : Set ℕ :=
    {m | ∀ G : SimpleGraph (Fin n),
      m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}
  ```

  If the author's definition is the same as this, the two statements match the r=5, n=44·45 cases exactly, and the maximum edge counts 366/385 also follow.

## 3. grep: files present pass, the rest could not be verified

Results of `git grep -nE 'sorry|admit|native_decide|axiom' -- '*.lean'`:

- The two #1011 files: only 9 lines of `#print axioms` commands. No forbidden tokens.
- The `sorry` in `theorems/*.lean` and the mention in `Audit.lean` are unrelated to #1011.
- The generated modules and vendor code are not in the repo, so I could not search them. The report's line 160 claim of "0 grep hits in the source" is not verified for the full source.

## 4. Axioms: could not be verified

- With the dependency modules missing, I could not run `#print axioms`.
- Author's record: lines 234, 235, and 240 of `STATUS.md` state that the two theorems use only the standard three
  (propext, Classical.choice, Quot.sound).
- That output is from a **cloud build**, not the Mac mini's full build (line 240).
  That build had 1,736 batch modules replaced with empty stubs (line 233).
  Line 158 of the report does not mention this circumstance.
- I tested with a small example in Lean 4.37.1 whether stubs could mask hidden axioms.
  Even after building the intermediate modules against the real batches and then replacing only the batches with empty files, the hidden axiom and
  `sorryAx` were still printed as-is. So the stubs alone do not invalidate the record.
  It does, however, rest on the premise that the intermediate modules were built against the real batches.
- Recommendation: keep in the repo the verbatim `#print axioms` output and build log from the Mac mini's 2,201/2,201 build.

## 5. Novelty: Palomar passes, the other two sites could not be verified

**Palomar (queried 2026-12-24, based on 4,132 registered results).** I queried the public search API
(`data.palomar-registry.org/api/v1/results`) with 6 search terms. Only two records match `1011` and `Erdos1011`, and there is no record settling n=44·45.

- `PALOMAR-2026-12-23-000135` (Nicolas Fernando Martini, registered 2026-12-23):
  proves the n=46 lower bound 406 with a 405-edge graph, and takes
  `IsLeast (thresholds 5 46) 406` with the n=47 upper bound (426) as an **explicit hypothesis**. The abstract ends with "The orders 25 to 45
  for r = 5 remain open." The attribution, conditional description, and quotation on lines 48~57 of the report are all correct.
- `PALOMAR-2026-11-28-000008` (Prabhav Agrawal, registered 2026-11-28): proved the formula for n≥47 and states that it extends Kitamura's n≥80. This matches the report.

**Could not be verified.** erdosproblemaday.com and erdosproblems.com were blocked by this session's network settings, so I could not open them. I could not verify whether those two sites have records for n=44·45, or Martini's submission date (2026-12-20) and review date (2026-12-21).

Supplementary checks:

- In 6 general web searches, I found no claim to have settled n=44·45.
- The Formal Conjectures file (commit above) contains only n=22~24 and n≥47 for r=5.
- The 3 GitHub issues dealing with #1011 (1337isnot1337/solved-conjectures 1344·1348,
  CGandGameEngineLearner/goldbach-proofs 7735) also do not give values for n=44·45.
  7735 proposes a finite-sum formula for all (r, n), but it is unreviewed and gives no numbers.

**Not appearing in search results is not a proof that no prior record exists.**

## 6. Overstatement of scope

Pass (based on the report's wording):

- n=41~43 are described as "at the computational-certificate level, Lean incomplete," with a warning not to cite n=40~43 as settled theorems (lines 71~73, 82~83).
- n=25~39 are described as open (line 79).
- For n=46, it states that no priority is claimed (lines 48~55).

Problems found:

- Line 70's claim for n=40, "module build 3,337/3,337 complete," has no supporting record in the repo.
  The last progress figure remaining in `STATUS.md` is 1,692/3,337 (line 122). Either keep a completion log or fix the wording.
- The statement on lines 166~168 that "trust comes from the fact that anyone can build and check it" is, because of 1-a and 1-b, currently not true. It also does not fit with this being a private repo.
- "Machine-verified" and "Lean verification complete" on line 4 and lines 74~75 are results from the author's machine. The fact that there is no independent reproduction should be stated alongside.

## Appendix: checks done before the scope was narrowed

This is what I checked under the original prompt, before the narrower scope was added. I did not use it as grounds for the verdicts above.

- **Lower bound:** I separately constructed and checked the graph obtained by blowing up one edge of the 23-vertex, 71-edge Mycielski graph. It has 366 edges at n=44 and 385 at n=45, is triangle-free, and by SAT solving is not 4-colorable but is 5-colorable. The lower bounds 366/385 are correct.
- **n=25~27:** I reproduced 97/106/116 by blowing up a 22-vertex graph. All are triangle-free and not 4-colorable, and larger than the formula values 95/105/115.
- **Discrepancy in the method description:** Line 130 of the report says n=45 is closed by the combined bound and price optimization alone. The Lean proof for n=45 uses the same lemma as n=44 and also uses a coverage condition (`hcov`). Section 4.2 should be revised to match the code.
- **Kitamura attribution:** The public repo's README and final theorem say n≥80, matching the report.
- **I could not read Agrawal's repo.** I did not verify the attribution of the reduction argument and the lower-bound construction.

## Overall verdict

**In its current state, it is better not to post this as a public record.** Upload the full source (generated modules, vendor code, build scripts) so a third party can build it, fix the descriptions in 1-b and 1-c, and check novelty on the remaining two sites; after that, it can be posted. The notice to attach then: "Built on the author's machine, no external independent reproduction, novelty is as of the search date and is not a proof of absence, the lower-bound construction and reduction framework are prior results, no priority claimed for n=46."
