# A residue form of the alternating floor sum (OEIS A075997)

## Statement

For an integer `n >= 0` let

```text
a(n) = floor(n/2) - floor(n/3) + floor(n/4) - floor(n/5) + ...
```

(the sum is finite, since `floor(n/j) = 0` for `j > n`). For integers
`a != b` let

```text
f(a,b) = 1  if (a+b) mod |a-b| != (a mod |a-b|) + (b mod |a-b|),
f(a,b) = 0  otherwise,
```

where `x mod d` denotes the least nonnegative residue of `x` modulo
`d > 0`.

**Theorem.** For every integer `n >= 0`,

```text
a(n) = sum_{k=1}^{n-1} f(n+k, n-k),
```

with the right-hand side read as the empty sum `0` when `n = 0` or
`n = 1`.

This is the conjecture recorded in OEIS A075997. The first values,
for `n = 0, 1, 2, ...`, are `0, 0, 1, 0, 2, 1, 2, 1, 4, 2, 3, 2, 5, ...`,
in agreement with the entry.

## Proof

For `n = 0` and `n = 1` both sides are `0`: every term
`floor(n/j)`, `j >= 2`, vanishes, and the sum over `k` is empty.
Assume `n >= 2`.

### Step 1: the residue term detects even quotients

Fix `k` with `1 <= k <= n-1`, and put `d = |(n+k) - (n-k)| = 2k > 0`.
Since `(n+k) - (n-k) = 2k = d`, the two numbers `n+k` and `n-k` have
the same residue `s` modulo `d`, so

```text
((n+k) mod d) + ((n-k) mod d) = 2s.
```

Write `n = qk + r` with `q = floor(n/k)` and `0 <= r < k`. Then
`2n = 2qk + 2r` with `0 <= 2r < 2k = d`, so

```text
(2n) mod d = 2r.
```

Also `n + k = (q+1)k + r`. Modulo `2k` this is `r` if `q` is odd
(because then `q+1` is even) and `k + r` if `q` is even. Hence

```text
s = r      if q is odd,
s = k + r  if q is even,
```

and therefore `2s = 2r` if `q` is odd, while `2s = 2k + 2r != 2r`
if `q` is even. Comparing with `(2n) mod d = 2r` gives

```text
f(n+k, n-k) = 1  if and only if  floor(n/k) is even.        (1)
```

Note that `k <= n-1` gives `q = floor(n/k) >= 1`, so an even `q`
here automatically satisfies `q >= 2`.

### Step 2: counting even quotients gives the alternating sum

By (1),

```text
sum_{k=1}^{n-1} f(n+k, n-k) = #{1 <= k <= n-1 : floor(n/k) even}.
```

Group the counted values of `k` by the even value `m = floor(n/k)`.
As noted, `m >= 2`; conversely, if `floor(n/k) = m >= 2` then
`k <= n/2 < n`, so no counted `k` is lost or gained by grouping over
all `k >= 1`:

```text
#{1 <= k <= n-1 : floor(n/k) even}
  = sum_{even m >= 2} #{k >= 1 : floor(n/k) = m}.
```

For each `m >= 1`, `floor(n/k) = m` holds if and only if
`n/(m+1) < k <= n/m`, so the number of such integers `k` is

```text
floor(n/m) - floor(n/(m+1)).
```

Therefore

```text
sum_{k=1}^{n-1} f(n+k, n-k)
  = sum_{even m >= 2} (floor(n/m) - floor(n/(m+1)))
  = floor(n/2) - floor(n/3) + floor(n/4) - floor(n/5) + ...
  = a(n),
```

where the last rearrangement is legitimate because all terms with
`m > n` vanish, so every sum involved is finite. This completes the
proof. ∎

## Remarks

- The boundary cases are included: `n = 0, 1` give `0 = 0`, and for
  `n >= 2` the term `k = n` would contribute `f(2n, 0)`, which is not
  part of the statement; consistently, `floor(n/n) = 1` is odd, so
  (1) shows it would contribute `0` if it were included. Values
  `k > n` are genuinely excluded: `floor(n/k) = 0` is even, and (1)
  is not claimed there since `n - k` would be negative.
- The proof is elementary and short. The identity between `a(n)` and
  the count of even values of `floor(n/k)` is closely related to
  identities recorded in OEIS A059851 and A075997; the content here
  is the equivalence (1) of the residue condition with the parity of
  the quotient, which settles the conjectured form as stated.
- `certificate.py` checks the three quantities — the alternating
  sum, the literal residue sum, and the even-quotient count —
  implemented independently, for all `n <= 2000` and for several
  large `n`.
