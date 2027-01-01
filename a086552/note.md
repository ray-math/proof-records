# A086552: smallest predecessor need not be prime

Date: 2027-01-01

## Statement

Let \(\tau(m)\) denote the number of positive divisors of a positive integer \(m\). OEIS A086552 lists integers \(x\ge 2\) for which \(\tau(x)/\tau(x-1)\) is an integer, and records the following two-part conjecture:

1. \(\tau(x)/\tau(x-1)=n\) has solutions for every \(n\).
2. If \(x\) is the smallest number for a given \(n\) such that \(\tau(x)/\tau(x-1)=n>1\), then \(x-1\) is prime.

This note disproves part (2) only. It does not prove or disprove part (1).

## Edge case

Read literally, part (2) already fails at \(n=2\): the least \(x\ge2\) with \(\tau(x)/\tau(x-1)=2\) is \(x=2\), since \(\tau(2)/\tau(1)=2/1=2\), while \(x-1=1\) is not prime.

That failure might be dismissed as an unintended boundary case. The counterexample below is not of that kind: it has \(n=17>2\) and \(x>2\), so part (2) remains false even if the \(n=2\) edge case is excluded or repaired.

## Counterexample

Take \(n=17\) and \(x=983040\). Then

\[
983040 = 2^{16}\cdot 3\cdot 5,
\qquad
\tau(983040)=(16+1)(1+1)(1+1)=68,
\]

whereas

\[
983039 = 241\cdot 4079,
\qquad
\tau(983039)=(1+1)(1+1)=4,
\]

using that \(241\) and \(4079\) are prime. Hence

\[
\frac{\tau(983040)}{\tau(983039)}=\frac{68}{4}=17.
\]

But \(983039=241\cdot4079\) is composite, so \(x-1\) is not prime.

It remains to check minimality: no smaller \(x\ge2\) satisfies \(\tau(x)=17\tau(x-1)\). This is a finite exact check over \(2\le x\le983040\), performed by `certificate.py` in two independent ways:

- Method 1 counts divisors by multiples: for each \(d\), add \(1\) to every multiple of \(d\) up to \(983040\).
- Method 2 computes \(\tau(m)\) from prime exponents, using a smallest-prime-factor sieve and the formula \(\tau(\prod p^{e_p})=\prod(e_p+1)\).

The certificate asserts that the two \(\tau\) tables agree on the whole range \(1\le m\le983040\), that the only \(x\) with \(2\le x\le983040\) and \(\tau(x)=17\tau(x-1)\) is \(x=983040\), and that the displayed factorizations, primality of \(241\) and \(4079\), compositeness of \(983039\), and divisor counts \(\tau(983040)=68\), \(\tau(983039)=4\) all hold. The divisor counts at the counterexample are also checked by direct divisor enumeration. The script uses only the Python standard library and prints `PASS`.

Therefore \(x=983040\) is the smallest number for \(n=17\) with \(\tau(x)/\tau(x-1)=17\), yet \(x-1\) is composite. This disproves part (2), including after the trivial \(n=2\) edge case is set aside.

## Scope

Only part (2) is disproved. Nothing here settles part (1). In particular, framing literature on consecutive divisor-function ratios was checked only to avoid overstating the scope: a general theorem that every positive rational occurs as a ratio of consecutive divisor counts would concern existence of solutions, as in part (1), and would not by itself determine whether the least solution for a given ratio has prime predecessor. The present record makes no claim about part (1).

## Novelty checklist

All checks below were made on 2027-01-01. The conclusion is only that no proof or disproof of part (2) was found in the sources checked; priority is not guaranteed.

- OEIS entry A086552 itself, opened directly: the entry still presents the two-part statement as a conjecture, with the example \(\tau(12)/\tau(11)=3\); no settlement of part (2) and no cross-references were shown in the fetched entry text.
- OEIS conjectures list, opened and searched: the same A086552 two-part conjecture is listed there; no settlement was shown.
- Left to Solve: searches for `A086552` on that site returned no entry, so no accepted proof, attempt, reduction, or dead end was found there.
- Sister and related OEIS material: the fetched A086552 entry showed no cross-references. The divisor-count entry A000005 was checked as the related \(\tau\) entry; it records \(\tau\) values and the product formula, with no statement settling the least-predecessor claim in A086552 part (2). No b-file or data table found in the checked material settled minimality for ratio \(17\).
- Zenodo: search by `A086552` returned no relevant record.
- arXiv: search by `A086552` and by the ratio phrase returned no A086552 settlement. A framing search found work on ratios of consecutive divisor-function values, including arXiv:2505.00727, whose abstract concerns attaining every positive rational as such a ratio; that is about existence, not about primality of \(x-1\) for the least solution, and it does not disprove or prove part (2).
- SSRN: search by `A086552` returned no relevant record.
- isitsolved: search by `A086552` and by the \(\tau(x)/\tau(x-1)\) phrase returned no relevant record.
- Conjecture author journal/records: the fetched OEIS entry did not identify a separate named conjecture author for the comment in the visible text, so there was no author-specific journal or record set to search beyond the entry, its programs, and identifier searches. This is a limitation of the novelty check.
- Formal Conjectures, Palomar, and GitHub: searches by `A086552` returned no relevant formalization, registry entry, or repository record for this conjecture.
- Exact-value searches: searches for `A086552` with \(17\) and \(983040\), for \(983040\) together with \(983039\) and divisor terminology, and for `A086552` with \(983040\) returned no relevant mathematical record. A search for the exact least-solution phrasing with \(\tau(x)\) and primality of \(x-1\) also returned no settlement.

## Adversarial checks

- Domain and off-by-one: the minimality range is \(2\le x\le983040\), inclusive at both ends, matching \(x\ge2\) so that \(x-1\ge1\) and \(\tau(x-1)\) is defined.
- Edge case: \(n=2\), \(x=2\) was checked separately and is not used as the main counterexample.
- Equality case: the ratio is exactly \(68/4=17\), not an inequality or approximate ratio.
- Factorization: \(2^{16}\cdot3\cdot5=983040\) and \(241\cdot4079=983039\) are asserted in the certificate; \(241\) and \(4079\) are checked prime by trial division, and \(983039\) is checked composite.
- Independent enumeration: divisor counts are computed by multiples and by prime exponents; the full tables must agree before the minimality assertion is accepted.
- Direct recount: \(\tau(983040)\) and \(\tau(983039)\) are also recomputed by direct divisor enumeration in the certificate.
- Wider search context: an exploratory sieve to \(5{,}000{,}000\) also found \(x=983040\) as the first occurrence for ratio \(17\); the proof needs only the certified range up to \(983040\).

## Honest size assessment

This is a small computational counterexample. It settles part (2) as false, robustly beyond the \(n=2\) boundary failure, but it is not a proof of the full two-part conjecture and it does not address part (1). The mathematical content is the exact minimality check for ratio \(17\) together with the factorization of \(983039\); there is no general theorem here about least solutions for other ratios.
