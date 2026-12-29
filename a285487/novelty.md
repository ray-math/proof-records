# Novelty check — A285487 limsup bound (2026-12-30)

Classification: apparently open slice; novelty is "proof not found"
level, not a priority claim.

| Source | Result |
|---|---|
| OEIS A285487 original + comments | Permutation known; "Conjecturally, a(n) ~ n" still stated; no limsup bound mentioned. Reconfirmed by search 2026-12-30. |
| Left to Solve item page | Directly opened 2026-12-30 (candidate file): oeis-a285487 returns 404, no item, hence no accepted proof or reduction on that board. |
| Sibling entries | A285655 (d_k family), A288164, A288923, A285744, A280659, A288798: a(n) ~ n conjectural throughout; no limsup slice found. |
| GitHub | Search "A285487": no relevant proof. |
| arXiv | Search: no relevant paper. |
| Zenodo / SSRN | Search: no record for A285487; greedy-permutation records found concern other rules. |
| Formal Conjectures / Palomar | Search "A285487" with those terms: no entry found. Registry not exhaustively enumerated — recorded as a partial gap. |
| Framing literature | Sigrist d_k / f_k / f(g,K) framework on OEIS; no general theorem found covering the limsup bound for this family. Other greedy permutation literature (Watts prime-sum, Yellowstone, coprime-neighbour rules) concerns different rules. |

Slice comparison: the trivial bound a(n) = O(n) from the OEIS extension
argument is excluded from the claim. The claimed slice is
limsup a(n)/n ≤ 1 (and the same for fixed threshold k), which is
strictly stronger than O(n) and does not settle a(n) ~ n.

Known risk: the proof is short, so the bound may be folklore among
specialists even though no written record was found. The success
estimate in the candidate file (~30% overall for a genuinely new
result) stands.
