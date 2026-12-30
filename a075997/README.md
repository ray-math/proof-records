# OEIS A075997: a residue form of the alternating floor sum

Hoechang Ray Kim, 2026-12-30.

Result: For every integer n >= 0, the alternating floor sum
floor(n/2) - floor(n/3) + floor(n/4) - ... equals
sum_{k=1}^{n-1} f(n+k, n-k), where f(a,b) = 1 if
(a+b) mod |a-b| != (a mod |a-b|) + (b mod |a-b|), and f(a,b) = 0
otherwise (the sum is empty, hence 0, for n = 0 and n = 1).

Novelty level: low / routine. The statement is the conjecture recorded
in OEIS A075997 (2016). The intermediate identity between the
alternating floor sum and a count of even values of floor(n/k) is
closely related to identities recorded in OEIS A059851 and A075997 and
mentioned in later literature on A308166; the residue function f form
was not found proved in the sources checked below. This should be
read as a short elementary settlement of the stated form, not as a
substantial new theorem.

Verification method: complete paper proof in note.md, plus
certificate.py, which implements the alternating sum, the literal
residue definition, and the even-quotient count independently and
checks them against each other for all n <= 2000 and for several
large values of n.

Sources checked on 2026-12-30, before and after the proof:
- OEIS A075997 as indexed (definition, terms, and the conjecture
  wording; the entry still labels it a conjecture).
- Left to Solve: site search for A075997 returned no result; no
  accepted proof or confirmed-result listing was found by search.
- Zenodo: search for A075997 returned only a paper on A308166 that
  cites A059851 and A075997 for the related alternating-floor-sum
  identity; it does not state the f form.
- arXiv: site search for A075997 returned no result.
- SSRN: site search for A075997 returned no result.
- General web search by A-number and by the key phrase f(n+k, n-k):
  no proof of the f form found.
- Sibling entry A059851 (count of odd values of floor(n/k)) and the
  A308166 literature above: related even/odd quotient identities,
  not the residue statement proved here.

Limit: novelty rests on search indexing. An unindexed or informal
proof of this elementary identity cannot be excluded.
