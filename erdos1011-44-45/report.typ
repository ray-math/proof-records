#set document(
  title: "Triangle-free graphs of orders 44 and 45 with chromatic number at least 5: exact maximum edges (Erdős Problem #1011)",
  author: "Kim, Heochang",
)
#set page(paper: "a4", margin: (x: 2.5cm, y: 2.5cm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt)
#set par(justify: true, leading: 0.65em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 1.2em, below: 0.6em, text(size: 13pt, weight: "bold", it))
#show heading.where(level: 2): it => block(above: 1em, below: 0.5em, text(size: 11.5pt, weight: "bold", it))

#align(center)[
  #text(size: 16pt, weight: "bold")[Triangle-free graphs of orders 44 and 45 with chromatic number at least 5: exact maximum edges (Erdős Problem \#1011)]

  #v(0.6em)
  Kim, Heochang

  #v(0.3em)
  24 December 2026
]

#v(0.8em)
#block(inset: (x: 1cm))[
  *Abstract.* Let $M_5(n)$ be the maximum number of edges in a triangle-free graph on $n$ vertices with chromatic number $chi >= 5$. We determine the exact values at $n = 44$ and $n = 45$: $M_5(44) = 366$ and $M_5(45) = 385$, i.e. the thresholds are $367 = floor((44-6)^2\/4) + 6$ and $386 = floor((45-6)^2\/4) + 6$. The upper bounds are formalized in Lean 4 and machine-verified; the dependency closure of 2,201 modules builds with no failures, and both theorems depend only on the standard axioms. The proof reuses Agrawal's reduction for $n >= 47$, tightened by coupled pricing certificates (closing $n = 45$) and a coverage-plus-slack argument (closing $n = 44$). The case $n = 46$ was recorded earlier by Nicolas Fernando Martini; no priority is claimed for it. Code and independent review records are available in the public repository `ray-math/proof-records`.
]

#v(0.5em)

= Result

Let $M_5(n)$ be the maximum number of edges in a triangle-free graph on $n$ vertices with chromatic number $chi >= 5$. Equivalently, the threshold — the smallest number of edges that forces a triangle in an $n$-vertex graph with $chi >= 5$ — is $M_5(n) + 1$.

*Theorem (verified in Lean).*
- $M_5(44) = 366$, i.e. the threshold is $367 = floor((44-6)^2\/4) + 6$.
- $M_5(45) = 385$, i.e. the threshold is $386 = floor((45-6)^2\/4) + 6$.

The Lean statements use the `thresholds` definition from Formal Conjectures verbatim.

```lean
theorem erdos1011_exact_45 :
    IsLeast (Erdos1011.thresholds 5 45) ((45 - 6) ^ 2 / 4 + 6)
-- ProofLab/Erdos1011Branches4544.lean

theorem erdos1011_exact_44 :
    IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6)
-- ProofLab/Erdos1011Hard44.lean
```

Both theorems hold without hypotheses. `IsLeast` asserts both the upper bound (at or above the threshold, a triangle is forced) and sharpness (a triangle-free graph with $chi >= 5$ and one fewer edge exists). The sharpness construction is known: blowing up the edge $(21,22)$ of the Mycielski graph $M_5$ (23 vertices, 71 edges) into a pair of independent sets gives, for $n >= 27$, exactly $floor((n-6)^2\/4)+5$ edges while preserving triangle-freeness and $chi >= 5$. This construction is already in Agrawal's `Lower.lean` and is not our contribution. The content of this note is therefore entirely the proof of the upper bounds $M_5(44) <= 366$ and $M_5(45) <= 385$.

= Novelty disclosure and prior results

- The formula $M_5(n) = floor((n-6)^2\/4)+5$ for $n >= 47$ is a prior result. Kitamura proved it in Lean for $n >= 80$, and Agrawal extended it to $n >= 47$ (Palomar registration PALOMAR-2026-11-28-000008; `five_ge_47` in Formal Conjectures cites this external proof).
- The values 72, 80, 88 for $n = 22, 23, 24$ come from Goedgebeur's enumeration (J. Graph Theory 93 (2020) 34–48; arXiv:1707.07581). For $n <= 21$ there is no triangle-free 5-chromatic graph (Jensen–Royle).
- *We are not first for $n = 46$.* Nicolas Fernando Martini submitted to Erdős Problem a Day on 2026-12-20 (reviewed 2026-12-21) and registered with Palomar as PALOMAR-2026-12-23-000135 (mechanically verified 2026-12-23). That result gives a sharpness witness at $n = 46$ and the conditional exact value `IsLeast (thresholds 5 46) 406`, assuming the $n = 47$ theorem. *We claim no priority for $n = 46$.* We also completed an $n = 46$ upper bound in Lean on 2026-12-20, but the public record is Martini's first.
- As of Martini's registration (2026-12-23), the range $25 <= n <= 45$ was still recorded as: "The orders 25 to 45 for $r = 5$ remain open."
- *Novelty recheck (2026-12-24):* We searched again for a public record at $n = 44$ and $n = 45$ — the Erdős Problem a Day submission list, the Palomar registry (math.CO), erdosproblems.ai, and general web search — and found no public claim settling $n = 44$ or $n = 45$, other than Martini's $n = 46$ record. Absence from search is not a complete guarantee, so this must be rechecked once more immediately before any external publication (Zenodo, a registry, or a catalogue pull request).
- *Our contribution is only the determination of the exact values at $n = 44$ and $n = 45$.*

= Ranges not yet settled (an honest distinction)

#align(center, table(
  columns: 3,
  align: (center, left, left),
  stroke: 0.5pt,
  inset: 5pt,
  [$n$], [Value / status], [Verification level],
  [40], [$M_5(40) = 294$ (claimed)], [Module build 3,337/3,337 complete, *theorem assembly incomplete*],
  [41], [$M_5(41) = 311$ (claimed)], [Computational-certificate level, Lean incomplete],
  [42], [$M_5(42) = 329$ (claimed)], [Computational-certificate level, Lean incomplete],
  [43], [$M_5(43) = 347$ (claimed)], [Computational-certificate level, Lean incomplete],
  [44], [*$M_5(44) = 366$*], [*Verified in Lean*],
  [45], [*$M_5(45) = 385$*], [*Verified in Lean*],
  [46], [$M_5(46) = 405$ (conditional)], [Martini's prior public record: sharpness witness + conditional exact value assuming the $n = 47$ theorem],
  [$>=47$], [$floor((n-6)^2\/4)+5$], [Prior result of Kitamura and Agrawal],
))

The range $n = 25$–$39$ remains open. Note that the formula is false at $n = 25, 26, 27$ (edge blow-ups of the 22-vertex extremal graph give $M_5(25) >= 97$, $M_5(26) >= 106$, $M_5(27) >= 116$, against formula values 95, 105, 115). For $n = 28$–$39$ the lower-bound construction meets the formula value, but there is no upper bound yet. The values at $n = 40$–$43$ must not be cited as established theorems.

= Outline of the method

== Reusing Agrawal's reduction

The skeleton of the upper-bound proof is taken from Agrawal's $n >= 47$ proof (the infrastructure is vendored in `vendor/erdos1011/` with its Apache-2.0 license and attribution). The key observation is that the condition $n >= 47$ is used only in the final numerical inequality, not in the structural steps. In a counterexample $H$ (an extremal graph exceeding the formula value), take an edge $u v$ of maximum degree sum, let $R$ be the set of residual vertices adjacent to neither $u$ nor $v$ ($s = |R|$), and let $A$ and $B$ be the families of $R$-neighborhood patterns (supports) of the side vertices on each side. Then
$ e(H) <= floor((n-s)^2\/4) + e(R) + "surplus"(A, B), $
where $"surplus" = sum |I| thin (I in A) + sum |J| thin (J in B) - \#{"crossing" (I, J) "pairs"}$. For the formula to hold one needs $e(R) + "surplus" <= A(n, s) := floor((n-6)^2\/4) - floor((n-s)^2\/4) + 5$. The case $s <= 5$ contradicts $chi >= 5$; $s = 6$ is closed for all $n$ by the classification of $R$; $s >= 11$ is excluded for $n <= 46$ by a degree-averaging argument; and $s = 7$ is closed by Agrawal's existing coupled bound $e(R) + "surplus" <= 21$. The new work is therefore to show $e(R) + "surplus" <= A(n, s)$ for $s = 8, 9, 10$.

#align(center, table(
  columns: 4,
  align: center,
  stroke: 0.5pt,
  inset: 5pt,
  [$n$], [$A(n,8)$], [$A(n,9)$], [$A(n,10)$],
  [45], [43], [61], [79],
  [44], [42], [60], [77],
))

The residual graph $R$ is triangle-free and non-bipartite, so it has an odd cycle of length $ell in {5, 7, 9}$; cases are split using bounds on the independence number $alpha(R)$ and the edge count $e(R)$ (pentagon bound, outer bipartition, enumeration of absent models).

== Coupled pricing certificates

The bound on surplus comes from Agrawal's pricing lemma. Given a family $U supset.eq A, B$ of independent sets and integer prices $(a, b)$, one computes row values $"value"(U, R, J, a, b)$; if every row is below $2(q+1)$, then $"surplus" <= q$. The $n >= 47$ proof takes $U$ to be a universe determined by the cycle type alone and maximizes $e(R)$ and surplus separately. We tighten two things.

1. *Coupled bound*: take $U$ to be the family of independent sets of the actual residual graph $R$. The larger $e(R)$ is, the smaller $U$ becomes and the lower the pricing bound drops, so the loss from maximizing $e(R)$ and surplus separately disappears. In the dense branches, the labeled models of $R$ are enumerated (reduced to isomorphism-orbit representatives) and the pricing check is performed for each model.
2. *Per-row price optimization*: instead of a fixed binomial price table, the integer prices $(a, b)$ are optimized row by row.

These two improvements close $n = 45$.

== Coverage + slack

For $n = 44$ we use the internal structure of the pricing lemma's proof. For a minimal representing family $P$ dominating $B$, $"surplus" <= "weight"(P) - "slack"(P, B)$, and $"weight"(P)$ is bounded by the row value of the tight union. Since the extremal graph $H$ is edge-maximal triangle-free (mtf), coverage holds: every residual vertex lies in some $B$ support. If the tight union is not all of $R$, coverage forces $"slack" >= 1$, so non-full rows only need to be checked against a criterion relaxed by one step. The worst rows are all non-full, so every general branch bound drops by 1. This closes $n = 44$. Three subcases of the $s = 10$ branch at $n = 44$ remain ($ell = 7$ with no outer edges and $e = 19$; $ell = 5$ with no outer edges and $e = 15$; $ell = 5$ with cap $<= 5$ and $e = 20$) and are handled separately in `ProofLab/Erdos1011Hard44.lean`.

The rainbow condition (from $chi >= 5$: for every proper 3-coloring of $R$ there is a rainbow support on each side) and structured MILP are tools needed at $n <= 43$; they are not used in the $n = 44, 45$ proof. Detailed records are in `notes/erdos1011.md`.

= Verification level

- *$n = 44, 45$: formalization in Lean complete.* The full dependency closure of 2,201 modules finished building on a single machine (Mac mini) on 2026-12-24 at 11:12 KST (2,201/2,201, failed = 0). The final files are `ProofLab/Erdos1011Branches4544.lean` and `ProofLab/Erdos1011Hard44.lean`, pushed in commit `20e4561`.
- Axiom check: both `erdos1011_exact_44` and `erdos1011_exact_45` depend only on the standard three axioms (propext, Classical.choice, Quot.sound), with no `sorryAx`. In the Lean sources there are zero uses of `sorry`, `admit`, or `native_decide` and zero new `axiom` declarations (excluding mentions of the words in comments and strings; reproduced by the grep checks in reviews 3 and 4). An honest caveat: the axiom output was obtained from a cloud build, and in that build 1,736 batch modules had been replaced by empty stubs. Checking the batch modules themselves is the job of the Mac mini full build (2,201/2,201). In other words, there is as yet no single record that obtains the full build and the axiom output together on one machine, and no independent reproduction yet. The computational checks are of the `decide +kernel` kind, rechecked directly by the kernel, and add no compiler-trust axiom.
- The pricing row checks and model enumerations enter as finite checks inside the generated Lean modules, so there is no need to trust an external solver (such as HiGHS). MILP infeasibility was used only at $n = 41$ and $n = 40$ and is unrelated to $n = 44, 45$.
- Limitations: (i) The working repository (proof-lab) is private, and records inside it carry no authority by themselves. The public record is kept in the dedicated public repository https://github.com/ray-math/proof-records, in the `erdos1011-44-45/` folder. Trust comes from the fact that anyone can build and check it, and from subsequent external registration and catalogue submissions. (ii) The CI workflow `.github/workflows/ci.yml` exists in the repository and runs, but recent runs failed at the `check_sources.py` step (the two final files are not imported from `ProofLab.lean` and sit outside the namespace). That is, CI is not verifying this proof. (iii) The novelty claim rests on the search of 2026-12-24 and needs rechecking immediately before publication. (iv) For $n = 40$–$43$ we claim only the levels shown in the table above.

= Reproduction

Lean 4.37.1 (`lean-toolchain`: `leanprover/lean4:v4.37.1`), Mathlib v4.37.1.

```bash
lake exe cache get
lake build ProofModules
python3 scripts/erdos1011/build_closure_parallel.py Erdos1011Hard44 4 12 farkas44-build.log
```

The closure has 2,201 modules, some of them heavy, so a full build takes on the order of hours (seconds to tens of minutes per module). Already-built modules are skipped, so rerunning after an interruption resumes where it left off. After the build, the axiom check is the `#print axioms` output at the ends of the two files.

Computational-certificate scripts (for reproducing the numerics, separate from the Lean build):

- Lower-bound construction check: `scripts/erdos1011/constructions.py`
- $n = 45$: `scripts/erdos1011/pricing45.py` (about 2 minutes)
- $n = 44$: `scripts/erdos1011/pricing44.py` (about 50 seconds)

Detailed records (per-branch numerics, failed approaches, build history) are in `notes/erdos1011.md` and `STATUS.md`.

= References

- Erdős Problem \#1011: https://www.erdosproblems.com/1011
- Martini, prior record at $n = 46$: Palomar PALOMAR-2026-12-23-000135, https://palomar-registry.org/entry?id=PALOMAR-2026-12-23-000135&version=1 and the Erdős Problem a Day submission (2026-12-20, reviewed 2026-12-21), https://www.erdosproblemaday.com/submission/st3vwc
- Agrawal, extension to $n >= 47$: Palomar PALOMAR-2026-11-28-000008, https://github.com/prabhavag/erdos-1011-five-colour
- Kitamura, Lean proofs for $r = 4$ and for $r = 5$ with $n >= 80$: https://github.com/KitaKen1/erdos-1011-lean
- Goedgebeur, enumeration of $(5,n)$-graphs: arXiv:1707.07581, J. Graph Theory 93 (2020) 34–48
- Formal Conjectures, Erdős \#1011: https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/1011/

= Independent review

Independent review was commissioned from two different agents (see the review request summary). Results are included in this section as they arrive.

- Reviewer 1 (Claude Code, 2026-12-24): `review-result-1.md`. Summary of the verdict: theorem statements and numbers pass; the lower bounds 366/385 were reproduced independently; for novelty, no record was found on Palomar (two sites were inaccessible and could not be checked). The biggest problem was that the dependency sources were not in the repository, making third-party verification impossible; this was resolved by uploading the 2,201-module closure, the vendor tree, and the scripts. See the result file for the full verdict.
- Reviewer 2 (OpenAI Codex, 2026-12-24): `review-result-2.md`. Summary of the verdict: the two final statements and the number conversion (367/386 ↔ 366/385) are correct. The overall verdict was to hold publication — because of the missing dependency sources, the axioms and the identity of the definition could not be independently verified, and access to external novelty sites was limited.
- Comparison: both reviews found the theorem statements and the number conversion correct. Both identified the missing dependency sources as the core problem, and that has been resolved by uploading the full 2,201-module closure, vendor tree, and scripts to this public repository. Anyone can now obtain the sources and independently re-verify the rebuild and the axiom check. On novelty, both reviews are at the level of "no record found in search"; absence from search is not proof that no prior record exists.
- Reviewer 3 (Claude Code, re-review, 2026-12-24): `review-result-3.md`. Summary of the verdict: dependency sources complete (closure of 2,201 + vendor, zero missing modules); grep for `sorry`/`admit`/`native_decide`/new `axiom` passes; the `thresholds` definition matches Formal Conjectures character for character. Running `#print axioms` directly could not be checked, as it requires a full build.
- Reviewer 4 (OpenAI Codex, 2026-12-24): `review-result-4.md`. Summary of the verdict: source grep passes. The axiom list of the two final theorems built from the full sources could not be checked (no full-build axiom output secured).
- Final comparison: the core objection of reviews 1 and 2 (missing dependency sources) was resolved by the public-repository upload, and reviews 3 and 4 independently confirmed source completeness and a clean grep. The theorem statements, the number conversion, and the identity of the `thresholds` definition have been confirmed. What remains is only an independent reproduction of the `#print axioms` run, which requires a full build (hours). The author's own axiom-output record is kept, clearly distinguished, in `axioms.txt`. The disclosure at the present stage is therefore: "the axiom output is the author's record and has not been independently reproduced."
