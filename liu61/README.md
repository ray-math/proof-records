# Liu's Conjecture 6.1, B branch only (Zagier B sequence supercongruence)

Hoechang Ray Kim, 2026-12-29.

## Statement and scope

Ji-Cai Liu, arXiv:2403.19503, Conjecture 6.1 concerns two sequences
(B and F) and a supercongruence u_{np} ≡ u_n + (1/2)p²(p/3)
B_{p−2}(1/3)·U_n (mod p³) for primes p ≥ 5.

**This record covers the B branch only.** For B,
u_n = Σ_k (−1)^k 3^(n−3k) C(n,3k) C(3k,2k) C(2k,k) and the claim
proved here is U_n = 3n²u_{n−1}, i.e.

  u_{np} ≡ u_n + (3/2)p²n²u_{n−1} (p/3) B_{p−2}(1/3) (mod p³)
  for all n ≥ 1 and primes p ≥ 5.

**The F branch is prior work and is not claimed:** Guo-Shuai Mao
(2023-12, ResearchGate preprint, doi:10.13140/RG.2.2.23378.73922)
already gave a full-proof claim for F. For B, Mao–Zhang (2023-05)
covered only n = 1, 2, 3.

Status of the manuscript: paper proof. The reduction to three
truncated-sum identities and the proofs of those identities are in
the files below; adversarial verification found no fatal error but
listed exposition gaps (derivations of the digit-splitting
expansions, one p-adic Gamma citation to be replaced by an
elementary step-sum argument, boundary cases) that still need to be
written out. Until those repairs are made, this should be read as a
proof with identified, repairable gaps, not a polished manuscript.
No Lean formalization.

## Files

- `proof-b.md` — reduction of the B branch to three truncated-sum
  identities (A)(B)(C) via band decomposition (in Korean).
- `t-identities.md`, `t13.md` — proofs of the three identities.
- `numeric.md`, `numeric.py` — numerical verification.
- `verify.md` — adversarial verification: gap list and repair plan.
- `novelty.md` — novelty check record (in Korean).

## Novelty and prior work

As of 2026-12-29 we could not find an all-n proof of the B branch in
Formal Conjectures, Palomar, Zenodo, SSRN, or GitHub. "Not found" is
not a claim that no proof exists. Known gaps: Mao's ResearchGate
preprints were assessed through the supercongruences-atlas catalogue
rather than read directly, and the Zenodo API query was blocked
(403), leaving that path unchecked. A competing tracker (the atlas)
is actively following this conjecture, so priority may change.
The novelty claim is limited to the all-n B-branch proof.
