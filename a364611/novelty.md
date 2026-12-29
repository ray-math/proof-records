# A364611 D(p) boundary formulas: novelty recheck

Date checked: 2026-12-29. Formulas in question (p≥5): a_p(p^m−1)=2^((p−1)m−1), a_p(p^m−2)=3^(m−1)·2^((p−2)m−1).
Conclusion: no prior formula or proof was found (at the level of "not found", not a confirmation of novelty). There are, however, the two corrections below.

## Corrections (differing from the earlier list)

- There is an entry for D(7): A364628. The earlier claim that there is "no entry for D(7), etc." is wrong. It is explicitly listed in the cross-references of A364611 and A356867.
- The p=3 special case of the first formula is already on record: A356867 contains a(3^n−1)=2^(2n−1) (Karttunen, 2023-09-17). So the first formula is a generalization of it, and the pattern itself is immediately visible from the prior record. The second formula takes a different form at p=3, a(3^n−2)=10^(n−1), and its general form has not been recorded.

## Sources checked

| Date | Source checked | Result |
|---|---|---|
| 2026-12-29 | OEIS A364611 internal page read directly (https://oeis.org/A364611/internal) | Latest revision #37, 2023-09-17. Only the definition, a one-line comment, Mathematica code, and cross-references (A005940, A356867, A364628). No formula |
| 2026-12-29 | OEIS A364611 edit history (https://oeis.org/history?seq=A364611) | Only the diffs from the initial submission process (2023-09) were seen. No trace of a formula being added or removed |
| 2026-12-29 | OEIS A364628 (D(7)) internal page and edit history | Latest #25, 2023-09-17. Only the definition, comment, and program; no formula. The edit history shows only the submission and b-file installation |
| 2026-12-29 | OEIS A356867 (D(3)) internal page read directly | Latest #64, 2025-07-01. Only p=3 formulas: Karttunen's permutativity argument, a(3^m+1), a(3^n−1)=2^(2n−1), the conjecture a(3^n−2)=10^(n−1), etc. No boundary formula for p≥5 |
| 2026-12-29 | SeqFan archive search (site:list.seqfan.eu for Doudna/A356867/A364611/Sycamore; general web search "seqfan Doudna") | No relevant results. However, the archive is poorly indexed by search engines, so this is recorded as "did not show up in search", not "does not exist" |
| 2026-12-29 | Framing literature: OEIS A005940 (D(2)) internal page read directly | Only the closed form via binary expansion, Sycamore's recursive definition (2022-09-23), and a link to Kutz 1981, "Two unusual sequences". No general-p or boundary formula |
| 2026-12-29 | Framing comparison: the A356867 family of formulas vs. the formulas in question | The first formula is a generalization of the recorded p=3 formula (see the correction above). The second formula differs in form from the p=3 case and is not a special case of an existing formula. Permutativity is excluded from the claim, since Karttunen's argument transfers to general p |
| 2026-12-29 | Zenodo re-search (site:zenodo.org for "A364611"/"A356867"/"Doudna sequence", formula strings) | No relevant records. Only CRISPR and unrelated greedy-sequence papers |
| 2026-12-29 | SSRN re-search (site:ssrn.com with the same keywords, and combined with "greedy permutation") | No relevant records. Only unrelated permutation-algorithm papers |
| 2026-12-29 | General web search for formula strings ("a(5^m-1)", etc., plus Doudna/A364611) | No relevant results |

## Remaining gaps

- The body of the SeqFan archive could not be searched directly (lack of indexing). The possibility that the formula was written on the mailing list cannot be ruled out.
- The OEIS edit history was examined only at the level of diff summaries; deleted draft comments were not checked exhaustively.
