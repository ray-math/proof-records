# Liu Conjecture 6.1 Novelty Check (2026-12-29)

## Conclusion

- **Conjecture 6.1 as a whole is not new.** For the F branch, a claim of complete resolution already exists.
- **The only remaining candidate is a proof of the B branch for all n.** I found no proof of B in full in the sources below.
- However, a competitor is already tracking it (see the atlas below). There is a race for priority.

Original: Ji-Cai Liu, arXiv:2403.19503v2, Conjecture 6.1 — p≥5, sequences B·F,
u_np ≡ u_n + (1/2)p²(p/3)B_{p−2}(1/3)·U_n (mod p³), where U_n is an integer sequence independent of p.
Initial values of U for B: 3, 36, 243, 1008, … / for F: 10, 240, 3780, …
https://arxiv.org/html/2403.19503v2/

## F branch: already resolved (important)

GitHub `sapinedamo/supercongruences-atlas` (the priority catalog by Pineda Montoya, author of the Hexagon δζ paper, updated 2026-12-26~28), AT-008 = Liu 6.1-F:
"Public full-proof claim", Guo-Shuai Mao (2023-12),
doi:10.13140/RG.2.2.23378.73922 (ResearchGate preprint).
Substituting F_n=(−1)^n Q_n gives U_n=10n²F_{n−1} (initial values 10, 240, 3780 agree).
That is, the Bernoulli coefficient for F has already been made explicit and claimed as proved. It must not be claimed as new.
(Caution: I did not read Mao's original itself directly — this cites the atlas's judgment.
Checking the RG original before starting is recommended.)

## B branch: partial results only

The same atlas, AT-007 = Liu 6.1-B: 1 case of "Public partial proof".
Guo-Shuai Mao, Chen Zhang (2023-05), doi:10.13140/RG.2.2.23176.19205/1 —
only n=1,2,3 (Sun's original cases). No claim of a proof for all n.
The atlas's review_230.csv also says "A few initial values do not establish the all-n statement."

## Results by source

### Inside Formal Conjectures (google-deepmind/formal-conjectures)
GitHub code search (2026-12-29):
- `"2403.19503" repo:…` 0 hits, `"Ji-Cai Liu" repo:…` 0 hits, issue search for the arXiv number 0 hits.
- The 3 hits for `Apery` and 8 for `supercongruence` are OEIS/Wikipedia entries and unrelated.
→ This conjecture itself is not in the repository (neither a formalization nor a resolved marker).

### Palomar, direct query
Official data API `data.palomar-registry.org/api/v1/results` (revision 4680):
q="Liu Apery Bernoulli supercongruence", "supercongruence Bernoulli",
"Ji-Cai Liu", "Apery-like Bernoulli" all entries=[].
→ No registered Lean proof.

### Zenodo / SSRN
- Zenodo: site searches for `"Ji-Cai Liu" supercongruence` and `"2403.19503"` show no related B·F proof.
  The related records are only Blanco Gómez's preprints on 7 sequences including δ (doi:10.5281/zenodo.24071393, etc.) and
  Hexagon supplementary materials. (Direct query of the Zenodo API was blocked with 403 — this route remains unchecked.)
- SSRN: site searches for `"Ji-Cai Liu"`, `"2403.19503"`, and supercongruence Bernoulli all show nothing relevant.

### GitHub as a whole
- Code search for `"Liu Conjecture 6.1"`: 0 hits. The 26 hits for `"2403.19503"` are mostly the atlas above and RSS collections.
- `farilyaz/MathProofs`: has interpolation drafts for 15 sporadic sequences including B·F.
  However, searching for `Bernoulli` within the repo gives 0 hits — this is not a proof of the Bernoulli coefficient formula (a different statement).
- Blanco Gómez's 7 sequences (Franel, Apéry, Domb, δ, ε, C, E) do not include B·F.

### Sister Hexagon δζ resolution claims — do they include B·F: no
- Hexagon 2612.08028 "The Two All-n Branches of Liu's Conjecture 6.2" (2026-12-26):
  δ·ζ only, mod p⁴, B_{p−3} coefficient. No mention of B·F. https://hexagonmath.org/2612.08028
- Hexagon 2612.08950v1 "Liu's Two Supercongruences…" (2026-12-27):
  δ·ζ only. No B·F. https://hexagonmath.org/2612.08950v1
- Searching Hexagon for "Liu's Conjecture 6.1" also yields no B·F paper.

## Judgment

- The only novel target: **the B branch for all n, with the coefficient U_n made explicit**.
- F has Mao 2023 as a prior claim, and δζ has the Hexagon 2026-12 prior claim — exclude both.
- Competition signal: the atlas authors are tracking AT-007 as partial and even left a search record on 12-26.
  Someone may already be aiming at B. If we start, speed matters.
- Remaining gaps: direct checking of the 2 Mao RG originals, and re-checking the Zenodo API (403).
