# OEIS A275288: five power conjectures proved

Hoechang Ray Kim, 2026-12-31.

## Result

For $m\ge1$, let $a(m)$ be the least $k$ such that some finite
set of distinct positive integers with maximum $k$, containing
$m$, has reciprocal sum $1$ (OEIS A275288). The entry records
five conjectures of the form $a(c^n)=t\cdot c^n$; all five
hold: for every $n\ge1$,
$$
a(2^n)=3\cdot2^n,\quad a(3^n)=2\cdot3^n,\quad
a(5^n)=4\cdot5^n,\quad a(6^n)=6^n,\quad a(7^n)=4\cdot7^n.
$$
Proof in `note.md`: a $p$-adic valuation lemma for the lower
bounds, and explicit sets attaining them.

## Novelty level

Low to moderate, elementary. The valuation argument is the
special-case form of a general lower bound already recorded
in the entry (which also conjectures that bound is always
tight; that general statement is not addressed here). The
content is the explicit constructions showing tightness for
these five families, settling the five conjectures as
recorded. Folklore risk is real; no prior proof of these five
formulas was found in the sources checked below.

## Verification method

- Analytic proof in `note.md`; no computation is needed
  beyond checking four subset sums
  $1,\frac32,\frac43,\frac{11}6$.
- `certificate.py` is a sanity check: it verifies the five
  constructions in exact rational arithmetic for
  $n=1,\dots,10$ (distinctness, containment, reciprocal sum
  exactly $1$, claimed maximum) and the four subset sums.

## Sources checked (2026-12-31, before and after the proof)

- OEIS A275288 (revision dated 2020-03-09), opened directly:
  the five formulas are still listed under "Conjectures",
  written in the entry's shorthand $a(2^n)=3n$ etc. with the
  values $a(8)=24$, $a(27)=54$, $a(25)=100$, $a(36)=36$,
  $a(49)\le196$ confirming the reading above. The entry also
  records a general lower bound and conjectures it is tight
  in general (confirmed there for arguments up to $40000$);
  the lower bounds here are special cases of it.
- Left to Solve: the generic address for this entry returned
  HTTP 404 and site search found no declaration-specific
  page, so no accepted proof is recorded there as far as
  could be checked.
- Sibling entry A092671 (which integers can be the largest
  denominator in a reciprocal-sum-$1$ set) has an accepted
  proof on Left to Solve; that is a different statement and
  does not record these five values. One qualification: the
  $6^n$ formula alone already follows from recorded facts
  there ($6$ is a member, every multiple of a member is a
  member, and $a(m)=m$ exactly for members), so the new
  content is the other four families plus the uniform
  treatment.
- GitHub search for the entry number returned no results.
- arXiv, Zenodo, SSRN, isitsolved: site-restricted searches
  for the entry number returned nothing relevant. These
  checks are search-based; an unindexed note cannot be ruled
  out.
