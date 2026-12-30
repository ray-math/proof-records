# Adversarial verification: squarefree σ(n) = a·φ(n), ω(n) = 4, a ≥ 3

Date: 2026-12-30. Target: `proof.md` and `verify.py` in this folder.
Claim audited: the squarefree solutions with ω(n) = 4 and integer a ≥ 3 are
exactly the 20 quadruples in the table (a = 3..12, none for a = 11).

## Verdict

**No fatal hole found.** The pruning is sound (no solution can be cut), the
forced last prime is handled correctly including all boundary cases, the
bound a ≤ 12 is correct, the sieve in `verify.py` computes primes, σ, φ,
ω and squarefreeness correctly, and an independent recomputation by
different methods reproduces exactly the same 20 solutions. A few
expository steps in `proof.md` are implicit rather than spelled out; they
are listed at the end and none of them is load-bearing. Novelty and the
references were not audited (out of scope).

Setup check: for squarefree n = p₁p₂p₃p₄, σ(n) = ∏(pᵢ+1) and
φ(n) = ∏(pᵢ−1) are correct, so equation (1), ∏ f(pᵢ) = a with
f(x) = (x+1)/(x−1), is the right reformulation. f is strictly decreasing
on x > 1 and f(x) > 1 for all finite x > 1; both facts are used below.

## 1. Pruning conditions f(p)^k ≥ R and f(p) < R

Both conditions are necessary for a genuine solution, so neither can cut
one. Formally, maintain the invariant that at each recursion node,
R = a / ∏_{chosen} f(pᵢ) > 1 and the k = 4 − |chosen| primes still to
come are strictly increasing and all > lo (the last chosen prime, or 1 at
the root). Initially R = a ≥ 3 > 1. Suppose the next prime of a genuine
solution is p.

- **f(p)^k ≥ R is necessary.** The remaining primes are p = q₁ < q₂ < …
  < q_k, so f(q₁) = f(p) and f(qᵢ) < f(p) for i ≥ 2 (f decreasing).
  Hence R = ∏ f(qᵢ) ≤ f(p)^k (in fact R < f(p)^k when k ≥ 2; the
  non-strict version used in the code is weaker, i.e. safer — it can only
  explore extra nodes, never cut a solution). The loop
  `while Fraction(p+1, p-1) ** k >= R` therefore cannot stop before
  reaching p: it starts at `next_prime(lo)`, the smallest prime > lo,
  steps through successive primes (so no prime is skipped), and stops
  only when f(p)^k < R, after which every larger prime also fails since
  f decreases. Termination is guaranteed because f(p) → 1 while R > 1 is
  fixed at the node.
- **f(p) < R is necessary (strict).** At the levels where a prime is
  chosen, k ≥ 2, so at least one factor remains after p, and every such
  factor is > 1. Thus R = f(p)·(product of factors > 1) > f(p).
  Equality f(p) = R would already force the total above a, so rejecting
  equality is correct, not a boundary loss. Equality genuinely occurs in
  the tree and is handled correctly, e.g. a = 3 at the root with p = 2
  (f(2) = 3 = R), a = 6 after choosing 2 with p = 3 (f(3) = 2 = R), and
  a = 9 after choosing (2, 3) with p = 5 (f(5) = 3/2 = R).
- **The skip does not break the loop.** Crucially, when f(p) ≥ R the code
  still advances to the next prime instead of stopping; since f
  decreases, larger primes may satisfy f(p) < R. This is load-bearing:
  e.g. for a = 4 after choosing p₁ = 2 (R = 4/3), the candidates
  p₂ = 3, 5, 7 all have f(p₂) ≥ R and are skipped, and the solutions
  come from p₂ = 11, 13, 17. A `break` there would have lost solutions;
  the code correctly uses a conditional recurse inside the `while`.
- **Invariant R > 1 is preserved.** Recursion happens only when
  f(p) < R, so the new R′ = R/f(p) > 1. Hence R ≤ 1 never occurs at any
  node (confirmed by instrumenting the recursion for a = 3..12: zero
  occurrences), and the finiteness argument (f(p)^k ≥ R bounds p) applies
  at every level.
- Strict increase is enforced by passing `lo = p` and starting the next
  level at `next_prime(lo)`, so repeated primes (non-squarefree n) are
  never generated.

As a sanity check on the logic (not a substitute for the argument above),
both pruning conditions were verified to hold, with the claimed
strictness, at every level of all 28 solutions for a = 2..12 (the 20 in
the table plus the 8 for a = 2).

## 2. Forced last prime p₄ = (R+1)/(R−1), boundary cases

With p₁, p₂, p₃ fixed, equation (1) forces f(p₄) = R. Since f is
injective on x > 1, there is at most one candidate: (p₄+1) = R(p₄−1)
gives p₄(R−1) = R+1, i.e. p₄ = (R+1)/(R−1). The code's acceptance test
`p.denominator == 1 and p.numerator > lo and is_prime(p.numerator)`
(with lo = p₃) is exactly "integer, prime, and > p₃"; short-circuiting
means `p.numerator` is only compared to lo when p is an integer, and
`Fraction` normalises to a positive denominator, so the test is sound.

Boundary cases:

- **R = 1:** f(p₄) = 1 has no finite solution, and the formula would
  divide by zero. The code guards with `if R > 1`, so no crash and no
  spurious acceptance. As shown in §1, R = 1 is in fact unreachable
  (it would require f(p₃) = R at the previous level, which is pruned),
  so the guard is belt-and-braces. Same for R < 1: f(p₄) > 1 always, so
  rejection is correct, and it is likewise unreachable.
- **p₄ = p₃:** rejected by `p.numerator > lo`. This case actually
  occurs: for a = 8 the triple (2, 5, 7) forces p₄ = 7 = p₃, correctly
  rejected (accepting it would give a non-squarefree n with ω = 3).
  p₄ < p₃ is rejected by the same test.
- **Composite or non-integer p₄:** rejected by the primality and
  denominator tests. Both occur in the tree, e.g. a = 11 with triple
  (2, 3, 5) forces p₄ = 10 (composite) — this is in fact the only
  near-miss for a = 11 — and a = 3, 4, 7 each have a non-integer forced
  p₄. Instrumenting the recursion shows every k = 1 leaf is classified
  as solution / non-integer / composite / p₄ ≤ p₃, with no other outcome.
- All arithmetic is exact (`Fraction`), including the power
  `Fraction(p+1, p-1) ** k` and the final division, so no floating-point
  rounding can flip a comparison or an integrality test.
- `is_prime` (trial division by 2 then odd d with d² ≤ m) and
  `next_prime` were checked against a naive implementation for all
  m < 5000 and on sample inputs including 1, 2, 3, 4, 13, 14, 90: exact
  agreement.

## 3. The bound a ≤ 12

Correct. The four distinct primes satisfy p₁ ≥ 2, p₂ ≥ 3, p₃ ≥ 5,
p₄ ≥ 7 componentwise (pᵢ is at least the i-th prime), and f is strictly
decreasing, so ∏ f(pᵢ) ≤ f(2)f(3)f(5)f(7) = 3·2·(3/2)·(4/3) = 12, with
equality only at (2, 3, 5, 7) — which is indeed the unique a = 12 entry.
Combined with a ≥ 3 integer, checking a = 3..12 is exhaustive. (The
componentwise-minima step is implicit in the phrase "maximized at the
four smallest primes"; it is standard and correct, but it is the one
place where a pedantic reader must fill in a line.) As a cross-check,
the independent search of §5 run at a = 13 and a = 14 returns no
solutions, consistent with the bound (the bound, not the search, is the
proof for a ≥ 13).

## 4. The sieve in `verify.py`

The sieve is correct, including its slightly subtle prime detection.

- **Prime detection** (`omega[p] == 0 and squarefree[p]`, p increasing):
  if p is composite it has a prime factor q ≤ p/2 < p, which was already
  processed and incremented `omega[p]`, so the test fails. If p is prime,
  no smaller prime divides it, so `omega[p]` is still 0; and
  `squarefree[p]` is still True because it is only cleared for multiples
  of q² (q < p prime), and q² ∤ p. So the test fires exactly on primes.
  (The `squarefree[p]` conjunct is redundant but harmless.)
- **ω and φ:** for each prime p, every multiple m gets `omega[m] += 1`
  (counts distinct prime factors, correct) and `phi[m] -= phi[m] // p`.
  The integer division is exact at the moment it is performed: before
  processing p, phi[m] = m·∏_{q|m, q<p}(1 − 1/q) = (m/∏q)·∏(q−1), and
  m/∏q is still divisible by p since p | m and p ∉ {q}. So the standard
  sieve recurrence yields φ(m) exactly.
- **Squarefree:** `squarefree[m]` is cleared exactly for multiples of
  p² over all primes p; n is non-squarefree iff some p² | n. Correct.
- **σ:** the double loop adds d to `sigma[m]` for every d | m. Correct
  by definition.
- **Filter:** `squarefree[n] and omega[n] == 4 and sigma[n] % phi[n] == 0`
  with `a = sigma[n] // phi[n] >= 3`; φ(n) ≥ 1 for n ≥ 2, so no
  division by zero. Correct.
- Direct audit: replicating the sieve's array construction at limit
  20000, the detected primes, and the ω, squarefree, φ, σ arrays agree
  with naive factorisation-based values for **every** 2 ≤ n ≤ 20000.
  `verify.sieve(limit)` also matches a naive filter at limits 100, 1000,
  5000, and the table products at limit 60000.

Caveat, correctly stated in `proof.md`: the sieve only covers
n ≤ 300000, so by itself it cannot prove completeness (a hypothetical
solution with n > 300000 would be invisible to it). Completeness rests
on the recursion of §1–2, whose search space is finite by the pruning
bound, not by any cap on n. The sieve is a genuine independent sanity
check within its range — the largest listed solution is
2·13·17·127 = 56134 < 300000, verified — but it is not, and is not
claimed to be, part of the completeness argument.

One non-load-bearing blemish: the comment above the a ≥ 13 assertion in
`main()` ("recursion for a=13 prunes immediately at p1=2 …") is muddled
— the recursion does not prune immediately at p₁ = 2 for a = 13. The
code does not rely on the comment; it asserts the clean bound
f(2)f(3)f(5)f(7) = 12 instead. Cosmetic only.

Also note `EXPECTED` is hard-coded, but this is not circular: the
recursion output is computed without reference to `EXPECTED` and then
asserted equal to it, each listed quadruple is checked directly against
∏(pᵢ+1) = a∏(pᵢ−1), and the sieve result is computed independently and
asserted equal to the products of `EXPECTED`. A wrong table entry would
fail the direct check; a missing entry would fail the recursion or sieve
comparison (within the sieve's range).

## 5. Independent recomputation (different methods)

Recomputed from scratch, deliberately not reusing `verify.py`'s pruning
bound or sieve:

1. **Table check:** all 20 quadruples are strictly increasing primes
   (trial division), satisfy ∏(pᵢ+1) = a∏(pᵢ−1), and also satisfy
   σ(n) = a·φ(n) with σ, φ computed naively from n itself (divisor sum
   and gcd count). Largest n = 56134. Count = 20, a = 11 empty.
2. **Complete search with a different, tighter bound:** DFS over primes
   (Eratosthenes list) where k remaining primes starting at ≥ p are
   bounded above by the product of f over the k smallest primes ≥ p
   (instead of f(p)^k), with the last prime solved in integers:
   R = u/v in lowest terms forces q = (u+v)/(u−v), requiring u > v,
   exact division, q prime, q > p₃. Result for a = 3..12: exactly the
   table, including empty a = 11. (Bonus: a = 2 gives exactly 8
   solutions, matching the remark in `proof.md`; a = 13, 14 give none.)
3. **Brute force over n ≤ 2,000,000** via a smallest-prime-factor sieve
   (different from `verify.py`'s sieve), factoring each n and filtering
   squarefree, ω(n) = 4, integer a = σ/φ ≥ 3: exactly the 20 products,
   nothing else in range.
4. `verify.py` itself runs clean: 101 recursion nodes in total across
   a = 3..12 (matching the number claimed in `proof.md`), recursion and
   sieve agree, exit OK.

## Minor expository gaps (non-fatal)

- a ≤ 12: the componentwise bound pᵢ ≥ (2, 3, 5, 7) is implicit (§3).
- "Every solution passes condition (2) at each level, so it is
  generated": this also needs (i) f(p) < R for solutions (§1), (ii) the
  loop enumerates successive primes and continues past f(p) ≥ R skips,
  stopping only when (2) fails, which is safe by monotonicity, and
  (iii) the forced p₄ of a solution passes the acceptance test. All
  true and visible in the code; the prose compresses them.
- The indexing "p₁ < … < p_j (j ≤ 2)" followed by "each of the first
  three levels" is slightly confusing but consistent: choosing p₃ is the
  j = 2 → k = 2 step.
- The muddled a = 13 comment in `verify.py` (§4). Cosmetic.

None of these affects the correctness of the theorem or the certificate.
