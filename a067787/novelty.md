# A067787 novelty recheck (2026-12-29, before starting + final)

Statement: the only n with pi(sigma(n)) = phi(n) are 3, 9, 34, 190, 224, 606, 680, 4128, 6996, 8928.
The OEIS entry contains no completeness conjecture sentence. We describe this only as a proof of completeness of the list, not as "solving a conjecture."

Places checked:
- OEIS A067787 body and comments checked directly: 10 terms, none up to 10^6 (Israel 2017-05-17),
  none up to 10^9 (Irvine 2024-01-05), keywords nonn,more, no completeness claim.
  https://oeis.org/A067787
- OEIS internal checked directly: latest revision #15, 2024-01-05. https://oeis.org/A067787/internal
  However, the full edit-history page could not be opened (gap). Only up to the latest revision visible in internal was checked.
- Left to Solve: https://lefttosolve.com/p/oeis-a067787 returns 404 on direct access,
  and site search also returned nothing. There appears to be no entry, but private or unindexed work cannot be ruled out.
- Sister entry A067786 (phi(n)=2pi(n)): a Lean proof was accepted on Left to Solve on 2026-11-28,
  with at least 3 attempters. The method may transfer, so the risk of being scooped is high.
  https://lefttosolve.com/p/oeis-a067786
- Sister entry A067788 (sigma(n)-phi(n)=pi(n)): terms continue up to 2.0e12, so it is not the same finite-list pattern.
  https://oeis.org/A067788/internal
- GitHub code and issue search done directly: 0 issues, 0 in google-deepmind/formal-conjectures.
  Among general code hits, the only relevant one is the jOEIS implementation. Formal Conjectures was checked down to repository code search.
- arXiv/Zenodo/SSRN/Palomar: site searches for "A067787" and statement keywords found no relevant proof.
  However, internal search on each site was not run directly, so this is a gap. The Palomar registry could not be queried internally either.
- Framing literature: the explicit pi·theta bounds of Dusart/Axler/Broadbent are only ingredients;
  no general theorem includes completeness of this list as a special case.

Classification: apparently open (no proof found). Not confirmed to be unsolved.
