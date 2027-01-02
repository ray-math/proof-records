# A186372: the two-inversion block-leader count

Date: 2027-01-02

## Statement

For an integer `n >= 0`, let `T(n, k)` be the number of permutations `p`
of `[n] = {1, ..., n}` such that the word formed by the leading entries
of the blocks of `p` has exactly `k` inversions. Here a block is a
maximal increasing consecutive run: a maximal contiguous segment of `p`
of the form `x, x+1, ..., y`. (This is the meaning used in the entry's
example `5412367`, with blocks `5`, `4`, `123`, `67` and leader word
`5416`, and in the entry's program, which splits `p` exactly where the
next entry is not one more than the current entry.)

**Theorem.** For every integer `n >= 0`,

```text
T(n, 2) = C(n+2, 6),
```

with the convention `C(N, 6) = 0` for `N < 6`. Thus
`T(n, 2) = 0` for `n <= 3`, and the values for `n = 4, 5, 6, 7, 8, 9, ...`
are `1, 7, 28, 84, 210, 462, ...`.

More precisely, the proof gives the refinement by the number `m` of
blocks: the number of such permutations with exactly `m` blocks is
`C(n-1, m-1) * C(3, m-4)` for `n >= 1` (zero unless `4 <= m <= 7`).

## Proof

For `n = 0` there is only the empty permutation, whose leader word is
empty and has `0` inversions, so `T(0, 2) = 0 = C(2, 6)`. Assume
`n >= 1` from now on.

### Step 1: encoding by leader set and rank pattern

Let `p` be a permutation of `[n]` with `m` blocks. Let
`L = {l_1 < l_2 < ... < l_m}` be the set of block leaders. Since the
blocks partition `[n]` into increasing consecutive runs, the block with
leader `l_j` is exactly the interval

```text
I_j = [l_j, l_{j+1} - 1]        (with l_{m+1} := n + 1),
```

and `1` belongs to `L` (the block containing `1` starts at `1`, so
`l_1 = 1`). The permutation `p` is the concatenation of the intervals
`I_{pi_1}, I_{pi_2}, ..., I_{pi_m}` in some order, where
`pi = (pi_1, ..., pi_m)` is a permutation of `[m]`, the *rank pattern*
of the leader word. The leader word is `l_{pi_1} ... l_{pi_m}`, which is
order-isomorphic to `pi`, so it has the same number of inversions as
`pi`.

Maximality of the blocks imposes one restriction on `pi`: no two
consecutive entries of `pi` may be of the form `(j, j+1)`. Indeed, the
interval `I_j` ends at `l_{j+1} - 1`; if `I_{j+1}` followed it
immediately, the two would merge into a single increasing consecutive
run, contradicting maximality. (For `j = m` there is no `j + 1`, and no
restriction arises.)

Conversely, given any subset `L` of `[n]` with `1 in L`, `|L| = m`, and
any permutation `pi` of `[m]` with no adjacent consecutive ascending
pair `(j, j+1)`, concatenating the intervals `I_{pi_1}, ..., I_{pi_m}`
defined as above produces a permutation of `[n]` whose blocks are
exactly those intervals: within each interval the entries increase by
`1` at each step, and at each junction the next leader is not one more
than the last entry of the previous interval, because the last entry of
`I_j` is `l_{j+1} - 1` (or `n` if `j = m`), so a junction could only
continue a run if the next interval were `I_{j+1}`, which the
restriction on `pi` forbids. Hence this construction is a bijection
between permutations of `[n]` with `m` blocks and pairs `(L, pi)` as
above, and the leader-inversion count of `p` equals `inv(pi)`.

Therefore, writing `f(m)` for the number of permutations `pi` of `[m]`
with `inv(pi) = 2` and no adjacent consecutive ascending pair,

```text
T(n, 2) = sum_m C(n-1, m-1) * f(m),
```

since `L` is determined by choosing the remaining `m - 1` leaders from
`{2, ..., n}`.

### Step 2: the rank patterns with two inversions

**Claim.** `f(m) = C(3, m-4)` for all `m >= 0` (so `f(4) = 1`,
`f(5) = 3`, `f(6) = 3`, `f(7) = 1`, and `f(m) = 0` otherwise).

First classify all permutations `pi` of `[m]` with `inv(pi) = 2`.
Swapping an adjacent inverted pair of entries reduces the inversion
count by exactly one: the swapped pair itself stops being an inversion,
and for any third entry, which lies either entirely before or entirely
after the two swapped positions, the number of inversions it forms with
the two swapped entries is unchanged. So `pi` can be sorted to the
identity by two adjacent swaps, and reversing those swaps, `pi` is
obtained from the identity by two adjacent swaps of entries. There are
three cases for the two swap positions.

*Same position twice.* This gives the identity, with `0` inversions;
excluded.

*Overlapping positions.* The two swaps act on three consecutive
positions holding values `a, a+1, a+2` in the identity. Swapping the
first two and then the last two gives `a+1, a+2, a`; swapping in the
other order gives `a+2, a, a+1`. Both contain an adjacent consecutive
ascending pair (`a+1, a+2` in the first, `a, a+1` in the second), so
neither is counted by `f(m)`, for any `a` and any `m`.

*Disjoint positions.* The swaps exchange the entries in positions
`(i, i+1)` and `(j, j+1)` with `j >= i + 2`. Then `pi` swaps the values
`i, i+1` and also `j, j+1`, and fixes every other value. We determine
when such a `pi` has no adjacent consecutive ascending pair.

The adjacencies inside each swapped pair are descending. At the
junctions: the entry before the first swapped pair (if any) is the fixed
value `i - 1`, followed by `i + 1`, which is not consecutive; the first
swapped pair ends with value `i`, followed either by `j + 1 >= i + 3`
(if `j = i + 2`) or by the fixed value `i + 2`, neither consecutive to
`i`; similarly the entry before the second swapped pair is not
consecutive to `j + 1`, and the second swapped pair ends with value
`j`, followed (if at all) by the fixed value `j + 2`. So the only
possible adjacent consecutive ascending pairs are between two
consecutive fixed positions `t, t+1`, which hold values `t, t+1`.

Hence `pi` is counted by `f(m)` if and only if its fixed positions
contain no two consecutive positions. The fixed positions lie in three
regions: before the first swapped pair, between the two swapped pairs,
and after the second swapped pair. A region with no two consecutive
fixed positions and bounded by swapped pairs (or the ends) can contain
at most one fixed position in this situation: more precisely, each
region consists entirely of fixed positions, so it has size at most `1`,
since two fixed positions in one region would be consecutive positions
with consecutive values. Conversely, any choice of region sizes
`(a, b, c)` with each of `a, b, c` in `{0, 1}` determines `i` and `j`
(and hence `pi`) uniquely: `i = a + 1`, `j = a + b + 3`, and
`m = a + b + c + 4`.

So the counted patterns are in bijection with subsets of the three
regions, with `m - 4` regions occupied, giving
`f(m) = C(3, m-4)`. Explicitly:

```text
m = 4:  2143
m = 5:  13254, 21354, 21435
m = 6:  132465, 132546, 213546
m = 7:  1324657
```

### Step 3: summation

Combining Steps 1 and 2, for `n >= 1`,

```text
T(n, 2) = sum_{m} C(n-1, m-1) C(3, m-4)
        = sum_{j=0}^{3} C(3, j) C(n-1, j+3)          (j = m - 4)
        = C(n+2, 6),
```

where the last step is the Vandermonde identity
`C(n+2, 6) = sum_j C(3, 3-j) C(n-1, 6-(3-j))`, using
`C(3, j) = C(3, 3-j)`. Binomial coefficients with lower index exceeding
the upper index are read as `0`, which handles `n <= 3` (then every term
has `m - 1 >= 3 > n - 1` or `f(m) = 0`). Together with the case `n = 0`,
this proves the theorem for all `n >= 0`. QED.

## Finite verification

`certificate.py` performs three independent finite checks and prints
`PASS`:

1. Direct enumeration of all permutations for `n = 0..9`, computing
   blocks as maximal increasing consecutive runs: the counts with two
   leader inversions are `0, 0, 0, 0, 1, 7, 28, 84, 210, 462`, matching
   `C(n+2, 6)`, and the refinement by block count `m` matches
   `C(n-1, m-1) C(3, m-4)` in every case.
2. Reconstruction through the encoding of Step 1 for `n = 0..12`:
   every encoded permutation is rebuilt from its leader set and rank
   pattern, checked to have exactly the claimed blocks and two leader
   inversions, and checked for duplicates; the counts are
   `0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716, 3003`. For `n <= 8`
   the encoded set of permutations is checked to equal the directly
   enumerated set, as a set.
3. Brute-force enumeration of rank patterns for `m = 0..9` with two
   inversions and no adjacent consecutive ascending pair, confirming
   `f(m) = C(3, m-4)` (in particular no patterns for `m = 8, 9`), the
   explicit pattern lists above, the exclusion of both rotation
   patterns for every offset `a = 1..29`, and the Vandermonde identity
   for `n = 0..50`.

The analytic proof covers all `n` with no gap between the finite checks
and the general argument: the only finite inputs are the pattern
classification, which is proved for all `m` in Step 2, and the
Vandermonde identity, which is exact.

## Adversarial review

The following failure modes were specifically hunted, with independent
implementations where applicable:

- *Block definition.* The phrase "maximal sequence of consecutive
  integers" could in principle allow decreasing runs; the entry's
  example and its program both pin blocks to increasing consecutive
  runs (split where the next entry is not one more than the current).
  The statement above records this explicitly, and the certificate uses
  the same definition by an independent implementation.
- *Merging condition.* The forbidden adjacency is exactly `(j, j+1)` in
  rank pattern, not `(j+1, j)`: descending junctions never merge runs.
  Checked by reconstruction in the certificate (leaders of every rebuilt
  permutation equal the prescribed leader word).
- *Touching swapped pairs.* The case `j = i + 2` (pattern `2143` and its
  extensions) is allowed; the junction values are `i` followed by
  `i + 3`, not consecutive. An earlier draft of the region count that
  required a gap between swapped pairs would have missed `f(4) = 1`;
  the direct enumeration for `n = 4` (count `1`, the permutation
  `2143`) catches this.
- *Rotation patterns.* Both overlapping-swap forms contain an adjacent
  consecutive ascending pair for every offset; verified symbolically in
  the proof and numerically for offsets `1..29` in the certificate.
- *Large `m`.* Fixed positions cannot be consecutive, so `m <= 7`;
  brute force confirms `f(8) = f(9) = 0`, guarding against a missed
  pattern family with many fixed points.
- *Boundary cases.* `n = 0` (empty permutation), `n <= 3` (count `0`),
  leader `1` forced in `L`, last interval ending at `n`, and binomial
  conventions are all handled explicitly and checked in the finite
  ranges above.
- *Summation indices.* The Vandermonde step was checked numerically for
  `n = 0..50` and against the entry's values
  `T(10, 2) = 924`, `T(11, 2) = 1716` from its rows file.

No counterexample or gap was found; the review changed the write-up only
by pinning down the block definition, the `n = 0` case, and the binomial
convention.

## Novelty check

The claim made here is only that no proof was found in the sources
checked on 2027-01-02, in two rounds (before the proof was written, and
again before finishing). The proof is short, so the checks were made
correspondingly deeper: exact-identifier searches, exact-formula
searches, and exact-value searches were all included.

### Round 1 (before proof), 2027-01-02

1. Left to Solve: a site-restricted search for the identifier `186372`
   returned no results, and an exact search for the problem identifier
   `oeis-a186372` returned only the OEIS entry itself; no entry page,
   accepted proof, attempt, or reduction was found. Recorded as
   confirmed-missing as far as site search shows.
2. Sister and related OEIS entries: the entry A186372 itself was opened
   directly; its comments still record `T(n, 2) = binomial(n+2, 6)` with
   a request for a proof, give `T(n, 0)` and `T(n, 1)` with a
   construction, and link only a rows file. That rows file (the b-file)
   was opened directly: it lists rows `n = 0..11`, from which
   `T(n, 2) = 0, 0, 0, 0, 1, 7, 28, 84, 210, 462, 924, 1716` for
   `n = 0..11`, matching the formula, with no proof attached. The
   related block-count triangle A010027 was opened directly; it counts
   permutations by number of blocks (same block definition) and gives
   formulas for that statistic only, nothing about leader inversions.
   No sister entry or sister file with a proof of this formula was
   found.
3. Preprint repositories: searches for the identifier on Zenodo, arXiv,
   and SSRN returned no record for this entry or formula (only generic
   pages about those repositories and unrelated items).
4. isitsolved and journal records: a search combining isitsolved with
   the identifier returned only the OEIS entry and unrelated items; a
   search combining the identifier with journal/permutation terms
   returned only the OEIS entry and unrelated permutation literature.
   No journal proof was found.
5. Framing literature: searches on restricted permutations, block
   leaders / leading entries with inversions, and the "profile" concept
   named in the entry's comments returned general literature on
   restricted permutations enumerated by inversions and on pattern
   avoidance, none of which states this block-leader formula or a
   general theorem that contains it as a special case. The entry's own
   reference is to a 1999 restricted-permutations paper, cited for the
   profile concept, and the entry still asks for a proof of the formula,
   so that reference does not settle it.
6. Exact-value searches: searches for the exact formula string with the
   identifier, and for the exact count `462` together with block leaders
   and inversions, returned only the OEIS entry and unrelated items.
7. OEIS comments and links, Formal Conjectures, Palomar: the entry's
   comments and its single link (the rows file) were read in full, as
   recorded in item 2; searches combining the identifier with Formal
   Conjectures and with the Palomar registry returned no matching
   record (only unrelated registry and formalization pages).

### Round 2 (before finishing), 2027-01-02

The key searches were repeated after the proof was drafted, on
2027-01-02, with the same outcome in every case:

1. Left to Solve: a site-restricted search for `186372` or
   "block leaders" again returned no results; still confirmed-missing
   as far as site search shows.
2. OEIS entry and sister data: exact searches combining the identifier
   with `T(n,2)`, with the exact formula `binomial(n+2,6)`, and with
   proof/theorem/solved terms each returned the entry A186372 as the
   only relevant hit, still showing the formula with a request for a
   proof and the same comments and single rows-file link as in round 1;
   no proof, sister entry, or sister file appeared.
3. Preprint repositories: a combined Zenodo/arXiv/SSRN search on block
   leaders and inversions returned only the OEIS entry and unrelated
   inversion literature; no record of this formula was found.
4. isitsolved and journal records: a search combining isitsolved with
   the identifier (both plain and `oeis-a186372` forms) returned only
   the OEIS entry and unrelated items; no journal proof was found.
5. Framing literature: the unrelated inversion literature returned in
   items 3 and 6 concerns ordinary inversion counts and pattern
   avoidance, not inversions of the block-leader word; no general
   theorem covering the formula was found.
6. Exact-value searches: a search on the exact phrase "leading entries
   of the blocks" together with the exact values `924` and `1716`
   returned only the OEIS entry and unrelated items.
7. Formal Conjectures and Palomar: a search combining those registries
   with the identifier returned only generic registry pages and
   unrelated records; no formalization or registry record for this
   entry was found.

Conclusion of both rounds: no proof found in sources checked on
2027-01-02.

## Significance

This settles a formula that the entry has recorded since 2011 with an
explicit request for a proof, and the proof explains *why* the count is
a single binomial coefficient: two leader inversions force the rank
pattern to be two disjoint adjacent swaps with at most one fixed block
in each of the three regions, and the resulting `1, 3, 3, 1` pattern
counts convolve with the choice of leader set into `C(n+2, 6)` by
Vandermonde. Honestly assessed, this is a clean but elementary
enumeration: the ingredients (adjacent-swap sorting, the merging
restriction, Vandermonde) are standard, and the result is a single
column of one triangle rather than a new method. What remains open is
everything else about the triangle: closed forms or asymptotics for
`T(n, k)` with `k >= 3`, where the rank-pattern classification becomes
substantially richer.
