# The two conjectures in OEIS A378145

Date: 2027-01-02

## Statement

OEIS A378145 (https://oeis.org/A378145) lists a triangle `T(n,k)`,
`0 <= k <= n`, read by rows, beginning

```
n\k: 0    1    2    3    4    5    6    7    8    9
0:   1
1:   1    1
2:   1    2    1
3:   2    4    3    1
4:   5    10   8    4    1
5:   14   28   23   13   5    1
6:   42   84   70   42   19   6    1
7:   132  264  222  138  68   26   7    1
8:   429  858  726  462  240  102  34   8    1
9:   1430 2860 2431 1573 847  385  145  43   9    1
```

with the explicit formula

```
T(n,k) = binomial(2n-k, n) * (n(3k+1) - 2k(k+1)) / ((2n-k)(2n-k-1))
         for 0 <= k < n,        T(n,n) = 1.
```

The entry records two conjectures. In precise form, with the domain
made explicit (the entry states `m > 0` and uses the triangle range
`0 <= k <= n`):

**Theorem 1 (parametrized binomial identity).** For all integers
`n, k, m` with `0 <= k <= n` and `m >= 1`,

```
sum_{i=0}^{n-k} binomial(i+m-1, i) * T(n, i+k) = T(n+m, m+k).
```

**Theorem 2 (floor-weighted row sum).** For every integer `n >= 0`,

```
sum_{k=0}^{n} (1 + floor(k/2)) * T(n, k) = A000108(n+1),
```

where `A000108(r) = binomial(2r, r)/(r+1)`.

Both statements are proved below, for the full stated domains,
including `n = k = 0`, `k = 0`, `n - k = 0`, `n - k = 1`, and `m = 1`.
Nothing in either conjecture remains open. The domain restriction
`k <= n` in Theorem 1 is the triangle's own range: for `k > n` the
left sum is empty while `T(n+m, m+k)` is outside the triangle, so the
entry's formula is read, as usual for a triangle, on `0 <= k <= n`.

## Proof

All series are formal power series; every manipulation is valid
coefficient by coefficient, with finite sums at each coefficient.

Let `c_r = binomial(2r, r)/(r+1)` for `r >= 0` (so `c_r = A000108(r)`)
and let

```
C(x) = sum_{r>=0} c_r x^r,        z = x C(x).
```

The standard quadratic relation is

```
C(x) = 1 + x C(x)^2,                                          (1)
```

equivalently `C(x) - x C(x)^2 = 1`, i.e.

```
C(x) (1 - z) = 1,        1/(1 - z) = C(x).                    (2)
```

### Lemma 1 (coefficients of powers of C)

For `k >= 0` and `d >= 1`,

```
[x^d] C(x)^k = k/(2d+k) * binomial(2d+k, d),
```

and `[x^0] C(x)^k = 1`.

*Proof.* Put `u = C(x) - 1`; by (1), `u = x (1+u)^2`. Coefficient
extraction for such an implicit equation gives, for `d >= 1`,

```
[x^d] (1+u)^k = (1/d) [t^{d-1}] k (1+t)^{k-1} (1+t)^{2d}
              = (k/d) binomial(2d+k-1, d-1),
```

which is also correct for `k = 0` (both sides are `0` for `d >= 1`).
Since `binomial(2d+k-1, d-1) = (d/(2d+k)) binomial(2d+k, d)`, the
claimed formula follows. The constant term is `1` because
`C(0) = 1`. QED

### Lemma 2 (column generating functions of T)

For `0 <= k <= n`, writing `d = n - k`,

```
T(n,k) = [x^d] (1 + z) C(x)^k
       = [x^d] C(x)^k + [x^{d-1}] C(x)^{k+1},                  (3)
```

where the second term is read as `0` when `d = 0`. Consequently

```
sum_{n>=k} T(n,k) x^n = (1 + z) z^k,                           (4)
```

and the bivariate generating function is
`sum_{n,k} T(n,k) x^n y^k = (1 + xC(x)) / (1 - y x C(x))`,
matching the generating function recorded in the entry; here it is
derived from the explicit formula, not assumed.

*Proof.* If `d = 0`, the right side of (3) is the constant term of
`(1+z) C(x)^n`, namely `1 = T(n,n)`.

Let `d >= 1`. By Lemma 1, the first term of (3) is

```
binomial(2d+k, d) * k/(2d+k).
```

The second term is `[x^{d-1}] C(x)^{k+1}`. For `d >= 2`, Lemma 1 gives
`((k+1)/(2d+k-1)) binomial(2d+k-1, d-1)`, and
`binomial(2d+k-1, d-1) = (d/(2d+k)) binomial(2d+k, d)`. For `d = 1`
the second term is the constant term of `C(x)^{k+1}`, namely `1`,
which agrees with the same expression:
`binomial(k+2, 1) (k+1) / ((k+2)(k+1)) = 1`. Hence for all `d >= 1`
the right side of (3) equals

```
binomial(2d+k, d) * [ k/(2d+k) + (k+1)d / ((2d+k)(2d+k-1)) ]
= binomial(2d+k, d) * (3dk + d + k^2 - k) / ((2d+k)(2d+k-1)),
```

since `k(2d+k-1) + (k+1)d = 3dk + d + k^2 - k`. (The denominator is
nonzero: `2d+k-1 >= 1` when `d >= 1`, with equality only at
`d = 1, k = 0`.)

On the other hand, the explicit formula for `T(n,k)` with `n = d + k`
has `binomial(2n-k, n) = binomial(2d+k, d)` (complementary lower
index), denominator `(2n-k)(2n-k-1) = (2d+k)(2d+k-1)`, and numerator
factor

```
n(3k+1) - 2k(k+1) = (d+k)(3k+1) - 2k^2 - 2k = 3dk + d + k^2 - k.
```

So the two expressions agree, proving (3). Summing (3) over `n >= k`
gives `x^k (1+z) C(x)^k = (1+z) z^k`, which is (4). QED

Note that (3) also shows every `T(n,k)` is an integer, since it is a
coefficient of a series with integer coefficients.

### Proof of Theorem 1

Fix `k >= 0` and `m >= 1`. For each `d >= 0` set

```
L_d = sum_{i=0}^{d} binomial(i+m-1, i) * T(k+d, k+i),
```

so the theorem is the case `d = n - k`, since then `k + d = n` and
`k + m + d = n + m`. By (3), `T(k+d, k+i) = [x^{d-i}] (1+z) C(x)^{k+i}`
for `0 <= i <= d`. Hence the generating series of the `L_d` is

```
sum_{d>=0} L_d x^d
  = sum_{i>=0} binomial(i+m-1, i) x^i (1+z) C(x)^{k+i}
  = (1+z) C(x)^k * sum_{i>=0} binomial(i+m-1, m-1) z^i
  = (1+z) C(x)^k / (1 - z)^m
  = (1+z) C(x)^{k+m},
```

using `sum_{i>=0} binomial(i+m-1, m-1) w^i = 1/(1-w)^m` and (2).
The coefficient of `x^d` on the last line is, by (3) applied with
column index `k+m` and difference `d`, exactly `T(k+m+d, k+m)`.
Therefore `L_d = T(k+m+d, k+m)` for every `d >= 0`, which is
Theorem 1. The case `m = 1` is the plain tail sum
`sum_{i=0}^{n-k} T(n, i+k) = T(n+1, k+1)`, and `n = k = 0` reads
`1 = T(m, m) = 1`. QED

### Proof of Theorem 2

Let `w_k = 1 + floor(k/2)`, so `w_0, w_1, w_2, ... = 1, 1, 2, 2, 3, 3,
...`. By the column generating functions (4), the generating series
of the row sums `S_n = sum_{k=0}^{n} w_k T(n,k)` is

```
sum_{n>=0} S_n x^n = (1+z) * sum_{k>=0} w_k z^k
```

(the sum over `k` is legitimate coefficientwise, since `z^k` has
`x`-adic order `k`). Pairing `k = 2j` and `k = 2j+1`, which both have
weight `j+1`,

```
sum_{k>=0} w_k z^k = (1+z) sum_{j>=0} (j+1) z^{2j}
                   = (1+z) / (1 - z^2)^2
                   = 1 / ((1-z)^2 (1+z)).
```

Therefore

```
sum_{n>=0} S_n x^n = 1/(1-z)^2 = C(x)^2
```

by (2). From (1), `x C(x)^2 = C(x) - 1`, so the coefficient of `x^n`
in `C(x)^2` is `c_{n+1} = A000108(n+1)`. Hence `S_n = A000108(n+1)`
for every `n >= 0`, including `n = 0`, where both sides equal `1`.
QED

## Verification

`certificate.py` (exact integer and rational arithmetic only) checks:

- the explicit formula reproduces all 66 listed terms (rows
  `n = 0..10`) and is integral for all 1891 entries with `n <= 60`;
- the coefficient formula (3), computed by independent power-series
  convolution starting from `C = 1 + x C^2` (no closed form used for
  the series), agrees with the explicit formula for all 1891 entries
  with `n <= 60`;
- Lemma 1's coefficient formula for all 3660 pairs `0 <= k <= 60`,
  `1 <= d <= 60`, against the same convolution series;
- Theorem 1 for all 17220 cases `0 <= k <= n <= 40`, `1 <= m <= 20`;
- Theorem 2 for all 121 cases `0 <= n <= 120`;
- an independent characterization recorded in the entry: the signed
  triangle `(-1)^(n-k) T(n,k)` inverts the A004070 triangle
  `A(n,k) = sum_{j=0}^{n-k} binomial(k, j)`; both product orders give
  the identity for all 676 entries `n, k <= 25`;
- edge cases `n = k = 0` (for `1 <= m <= 30`), `d = 0`, `d = 1`
  (`T(n, n-1) = n`), `k = 0` (`T(n,0) = c_{n-1}` for `n >= 1`), and
  `m = 1`.

Output of a fresh run on 2027-01-02:

```
PASS
listed_terms=66 integral_entries=1891
coefficient_formula_entries=1891 lemma_coefficients=3660
conjecture1_cases=17220 (0<=k<=n<=40, 1<=m<=20)
conjecture2_cases=121 (0<=n<=120)
matrix_inverse_entries=676 (both orders, n,k<=25)
edge_cases=n=k=0, d=0, d=1, k=0, m=1 all checked
```

The analytic proof covers all parameters with no seam against the
certificate ranges: Lemma 2 is proved for every `0 <= k <= n`
(including the boundary cases `d = 0`, `d = 1`, `k = 0` separately),
and Theorems 1 and 2 are then formal-power-series identities valid
for all `n, k, m` in the stated domains. The certificate is a finite
sanity check, not part of the logical chain.

Adversarial review performed: (i) the literal entry text does not
state the range of `k` in Theorem 1; the domain was fixed to the
triangle range `0 <= k <= n`, outside which the statement is not
meaningful as written; (ii) the coefficient formula in Lemma 1 was
checked at `k = 0` and the second term of (3) at `d = 1`, the two
places where a generic formula could silently fail, and both are
handled explicitly in the proof; (iii) `T(n,0) = c_{n-1}`, not `c_n`,
was confirmed against the data before identifying the column
generating functions (an off-by-one here would break both theorems);
(iv) the matrix-inverse characterization, which plays no role in the
proof, was verified independently as a cross-check that the explicit
formula was transcribed correctly.

## Novelty check

Claim made: **no proof found in sources checked on 2027-01-02.** The
proof above is short, so the check was done in two rounds (before
writing the proof, and again before finishing), including exact
formula and exact value searches.

Round 1 (2027-01-02, before the proof was written):

1. Left to Solve: web search for the entry number on that site
   returned no problem page for A378145 (neighbouring entries such as
   A378722 and A378929 do have pages); the site's OEIS program page
   (https://lefttosolve.com/programs/OEIS) was opened and contains no
   occurrence of `378145` in the fetched text. Recorded as: no entry
   found, so no accepted proof, attempt count, or reduction there.
2. Sister/related entries: A378145 itself
   (https://oeis.org/A378145) still labels both statements
   "Conjecture" and gives no proof, comment, or link resolving them;
   its b-file (https://oeis.org/A378145/b378145.txt) is synthesized
   from the entry and contains exactly the 66 listed terms, nothing
   more. The two entries it references were opened directly:
   A004070 (https://oeis.org/A004070) and A000108
   (https://oeis.org/A000108); neither contains any occurrence of
   `378145`, and neither states these identities.
3. Preprints: search `"A378145" zenodo OR arxiv OR ssrn` returned no
   relevant result.
4. Solved-status registries and author records: search
   `"378145" isitsolved OR "formal-conjectures" OR palomar OEIS`
   returned no record for this entry (results concerned an unrelated
   problem numbered 145). The fetched entry text does not expose an
   author field, so an author-name search was replaced by exact
   A-number and exact formula searches (items 6-7), which found only
   the entry itself.
5. Framing literature: the triangle is a triangular array with
   column generating functions `(1+z) z^k`, `z = x C(x)`, i.e. it sits
   inside the standard theory of such arrays and of the series `C(x)`;
   a search for that theory together with this triangle's inverse
   characterization found general background only, not these two
   identities. Honest consequence: once the column generating
   functions are known, both conjectures are routine corollaries, and
   the entry already records the bivariate generating function. The
   contribution here is the derivation of that generating function
   from the explicit formula (Lemma 2) plus the two deductions, and
   the removal of the "Conjecture" label; no deeper novelty is
   claimed.
6. Exact-value search: the row segment `"9724, 8294, 5434, 3003,
   1430, 583"` occurs only in the A378145 entry.
7. Exact formula searches: `"binomial(i+m-1, i)" "T(n, i+k)"` occurs
   only in the A378145 entry; `"A378145" conjecture proof` and
   `"378145" OEIS triangle` likewise returned only the entry (plus
   unrelated pages). No formalization record was found.

Round 2 (2027-01-02, after the proof and certificate were complete):

8. Search `"A378145" proof OR proved OR solution`: the only relevant
   result is the entry itself, still labelling both statements
   "Conjecture"; remaining results concern the unrelated problem
   numbered 145.
9. Search `"1 + floor(k/2)" "T(n, k)" A000108`: the only occurrence
   of the floor-weighted identity is the A378145 entry.

No source checked in either round contains a proof, a refutation, or
a formalization of either statement.

## Plain-language explanation

The triangle's rows start with the famous counting numbers
`1, 1, 2, 5, 14, 42, ...` (shifted by one row) and end in `1`s. The
first conjecture says: take a row, start at some column, weight the
remaining entries by the binomial weights `1, m, m(m+1)/2, ...` for
any chosen `m`, and add them up; you always land exactly on a single
entry of a later row, shifted by the same `m`. The second says: weight
a whole row by `1, 1, 2, 2, 3, 3, ...` and add; you get the next
counting number `A000108(n+1)`. Both facts become transparent once
each column of the triangle is recognized as the coefficients of one
simple series, `(1+z) z^k` where `z = x C(x)`; after that, each
conjecture is a one-line geometric-series computation.

## Honest assessment

This is a minor result, and it should be reported as such. The two
statements were genuine open labels in the entry, and both are now
proved in full with no case left open, which is satisfying
housekeeping. But the proof is short and the key generating function
was already recorded in the entry itself; the only real work was
deriving that generating function from the explicit formula and
checking the boundary cases. It does not open new territory, and a
specialist would likely regard it as an exercise. Its value is that
two "Conjecture" labels can be retired with a complete, checkable
argument.
