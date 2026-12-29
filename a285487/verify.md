# Adversarial verification — limsup a(n)/n ≤ 1 for OEIS A285487

Date: 2026-12-30
Scope: `proof.md` (mathematical argument) and `verify.py` (numerical check).
Novelty/priority is **not** assessed here; that is the separate claim in
`novelty.md`.

## Verdict

**PASS — no logical hole found.** Every step of the proof is correct.
There are three small exposition gaps (points used implicitly but not
spelled out), listed in §3; none affects validity, and each is closed
below in one line. The numerical claim in `proof.md`/`README.md`
(first 20 terms agree with OEIS; max a(n)/n over 50000 ≤ n ≤ 100000
≈ 1.0006) is confirmed by an independent reimplementation.

## 1. Step-by-step attack

### 1.1 Unused-integer count

Claim: before a(n) is chosen, the number of unused integers in
[1, X], X = (1+ε)n, is at least ⌊X⌋ − (n−1) ≥ εn − 1.

Attack: some of the n−1 used integers might exceed X, or X might not
be an integer. Both go the right way: used integers inside [1, X]
number **at most** n−1, and integers x with 1 ≤ x ≤ X number exactly
⌊X⌋. So unused count ≥ ⌊X⌋ − (n−1) ≥ (1+ε)n − 1 − n + 1 = εn.
The stated εn − 1 is even weaker than what holds. **Correct.**

### 1.2 Ineligibility of unused x ≤ X

Claim: if a(n) > X, every unused x ≤ X satisfies
ω(a(n−1)x) ≤ 4.

Attack: could such an x have been skipped for another reason?
No: the greedy rule picks the smallest unused positive integer with
ω(a(n−1)·) ≥ 5. Any unused x ≤ X < a(n) was a smaller candidate, so
it must have failed the condition, i.e. ω(a(n−1)x) ≤ 4 (ω is
integer-valued, so "< 5" = "≤ 4"). This uses only that a(n) is
defined; existence of the sequence for all n is taken from OEIS
(permutation claim), and the proof correctly does not use the
permutation property itself. **Correct.**

### 1.3 Direction of the ω inequalities

Claim: ineligibility forces ω(x) ≤ 4.

ω(a(n−1)x) = |P(a(n−1)) ∪ P(x)| where P(m) is the set of prime
divisors. Hence max(ω(a(n−1)), ω(x)) ≤ ω(a(n−1)x) ≤
ω(a(n−1)) + ω(x). The **lower** bound (max) is the one used:
ω(a(n−1)x) ≤ 4 ⇒ ω(x) ≤ 4 and also ω(a(n−1)) ≤ 4. The parenthetical
in the proof ("if ω(x) ≥ 5 or ω(a(n−1)) ≥ 5 then x would be
eligible") is exactly this. Note the case ω(a(n−1)) ≥ 5 cannot
actually occur under the assumption a(n) > X (then every unused x is
eligible and a(n) = least unused ≤ n ≤ X), but the deduction
ω(x) ≤ 4 is valid regardless, via the max inequality applied to each
ineligible x. The upper bound ω(a(n−1)x) ≤ ω(a(n−1)) + ω(x) is
stated but not needed; it is also true. **Correct, directions right.**

### 1.4 Density of {ω ≤ 4} via Turán–Kubilius / Chebyshev

This is the step most worth attacking. Let
S(x) = #{p ≤ √X : p | x}, μ = Σ_{p ≤ √X} 1/p.

(a) *S(x) ≤ ω(x)*, since S counts a subset of the prime divisors.
Hence ω(x) ≤ 4 ⇒ S(x) ≤ 4. (Used implicitly in the first Chebyshev
inclusion; see §3.)

(b) *μ = log log X + O(1) → ∞.* Mertens' theorem for primes gives
Σ_{p ≤ y} 1/p = log log y + O(1). With y = √X,
log log √X = log(½ log X) = log log X − log 2, absorbed in O(1).
**Correct.** In particular μ > 4 for large X, so μ − 4 > 0 and
S(x) ≤ 4 implies |S(x) − μ| ≥ μ − S(x) ≥ μ − 4. The inclusion
{ω ≤ 4} ⊆ {|S − μ| ≥ μ − 4} is valid; passing to the two-sided
deviation only enlarges the set, which is the safe direction for an
upper bound. **Correct.**

(c) *First moment.* Σ_{x ≤ X} S(x) = Σ_{p ≤ √X} ⌊X/p⌋
= Xμ + O(π(√X)). Each floor contributes error in (−1, 0]; the total
error is at most π(√X) ≤ √X = o(X) (trivial bound suffices; PNT not
needed). **Correct.** (Sum over x ≤ X means x = 1, …, ⌊X⌋; ⌊X/p⌋
counts multiples of p in that range.)

(d) *Second moment.* S(x)² = Σ_p 1_{p|x} + Σ_{p≠q} 1_{p|x}1_{q|x},
so Σ_x S(x)² = Σ_p ⌊X/p⌋ + Σ_{p≠q} ⌊X/(pq)⌋, using pq | x iff
p | x and q | x for distinct primes p, q. Bounding floors above by
their arguments: ≤ Xμ + X Σ_{p≠q} 1/(pq) ≤ Xμ + Xμ², since
Σ_{p≠q} 1/(pq) = μ² − Σ_p 1/p² ≤ μ². **Correct, direction right**
(floors bounded above in an upper bound).

(e) *Variance bound — the one place a sign error could hide.*
Expanding with N = ⌊X⌋ terms:
Σ_x (S(x) − μ)² = Σ S² − 2μ Σ S + Nμ².
To upper-bound this one needs an upper bound on Σ S² (have it:
≤ Xμ + Xμ²), a **lower** bound on Σ S (have it from (c):
Σ S = Xμ + O(√X), error signed), and N ≤ X. Hence
Σ (S−μ)² ≤ (Xμ + Xμ²) − 2μ(Xμ + O(√X)) + Xμ²
= Xμ + O(μ√X) = O(X log log X).
The Xμ² terms cancel exactly (−2 + 1 + 1 = 0); the error
O(μ√X) = o(X). The proof's stated "Xμ + o(Xμ)" is consistent with
this (o(X) error in Σ S becomes o(Xμ) after multiplying by 2μ, and
Nμ² = Xμ² + O(μ²) with O(μ²) = o(Xμ)). **Correct** — but the
expansion is not shown in `proof.md`; a reader must supply it, and
it is the only step where the direction of an estimate matters
subtly. See §3.

(f) *Chebyshev.* #{x ≤ X : |S(x) − μ| ≥ μ − 4} · (μ−4)²
≤ Σ_x (S(x) − μ)² = O(X log log X). Since μ ~ log log X,
(μ−4)² ~ (log log X)², giving #{ω(x) ≤ 4} = O(X / log log X) = o(X).
**Correct.**

### 1.5 Contradiction and quantifiers

For fixed ε > 0, X = (1+ε)n → ∞ with n, and the ≥ εn − 1 unused
integers ≤ X all satisfy ω(x) ≤ 4, while the total count of such
x ≤ X is o(X) = o(n). Since εn − 1 is a fixed positive proportion
(ε/(1+ε)) of X, this is impossible for large n. Hence
a(n) ≤ (1+ε)n eventually. ε arbitrary ⇒ limsup a(n)/n ≤ 1.
Quantifier order is right: the threshold n₀ depends on ε, as it may.
**Correct.**

### 1.6 Scope of the generalization

Claim: same proof for every fixed threshold k ≥ 1 (family d_k of
OEIS A285655, d_5 = A285487, d_6 = A285655 itself; definition
confirmed against the OEIS entry).

Replacing 5 by k and 4 by k−1: ineligibility forces ω(x) ≤ k−1;
#{ω ≤ k−1} = o(X) by the same Chebyshev argument once μ > k−1,
which holds for large X since k is **fixed**. Edge case k = 1:
ω(x) ≤ 0 means x = 1, count 1 = o(X); Chebyshev with μ − 0 also
works (S(x) ≤ 0 ⇒ |S(x) − μ| = μ). d_1 is the natural numbers,
limsup = 1, consistent. **Correct for every fixed k ≥ 1.**

What is **not** claimed and not proved (proof.md is honest about
this): liminf a(n)/n ≥ 1, hence a(n) ~ n; any rate of convergence;
uniformity in k (n₀ depends on k; k growing with n is not covered);
anything about sibling rules (e.g. lag-2 condition A288164) — though
the argument would adapt to any greedy rule where ω(x) ≥ k alone
makes x eligible, that extension is not asserted.

One implicit assumption: d_k is defined for all n. This follows from
OEIS (d_k is a permutation) or directly: infinitely many unused x
have ω(x) ≥ k, and any such x is eligible regardless of the previous
term, so the greedy choice always exists. Worth one sentence if the
note is to be standalone; not a gap given the OEIS citation.

## 2. Numerical check (`verify.py`)

Code audit:

- ω sieve: for each prime p (detected via `is_comp` marking of
  multiples m > p), increments ω[m] for all multiples m of p.
  Each integer is incremented once per distinct prime divisor.
  **Correct.**
- Greedy scan starts at `least_unused` (all smaller integers are
  used, maintained correctly) and takes the first unused x with
  ω(x) ≥ 5, or ω(prev) ≥ 5, or union_ω(x) ≥ 5. The first two are
  valid shortcuts (union ≥ each part); `union_omega` computes
  |P(prev) ∪ P(x)| by trial division. Trial divisors include odd
  composites (9, 15, …), but a composite d can never divide the
  remaining t after its prime factors have been divided out, so only
  primes are ever added to the set. Edge cases prev = 1 or x = 1 give
  the empty set. **Correct.**
- `a[1] = 1` hardcoded; matches OEIS (offset 1, first term 1).
- Weaknesses (not correctness bugs at the stated N): `BOUND = 4N +
  10000` is unjustified in the code — if some a(n) exceeded BOUND the
  script would crash with IndexError rather than silently produce a
  wrong answer; there are no assertions (OEIS comparison is by eye);
  it is slow (redefines `union_omega` each step, trial-divides every
  candidate). Run here at N = 20000 it took ~73 s.

Reproduction: `verify.py 20000` printed first 20 terms
1, 2310, 2, 1155, 4, 1365, 6, 385, 12, 455, 18, 595, 22, 105, 26,
165, 14, 195, 28, 255 — identical to OEIS A285487 — and
max a(n)/n = 7.0833 at n = 168 ([100, 20000]), 1.8894 at n = 2612
([1000, 20000]), 1.1845 at n = 11568 ([10000, 20000]).

An independent C reimplementation (different eligibility test:
ω(prev) + ω(x) − #{p | prev : p | x} ≥ 5) reproduced all of the
above exactly and extended to N = 100000 in < 0.1 s:
max a(n)/n over [50000, 100000] = **1.000606 at n = 57733**
(a(n) = 57768), confirming the claimed ≈ 1.0006; max a(n) over
n ≤ 100000 is 100005, far below BOUND = 410000, so the script's
bound is safe at this N; least unused after 100000 terms is 99998.

Caveat on what the numerics show: they are a sanity check only, and
they do not exercise the asymptotic step. μ > 4 requires roughly
Σ_{p ≤ √X} 1/p > 4, i.e. X on the order of 10^36 (Mertens), and at
X = 100000 the density of {ω ≤ 4} is still 0.9816 — nowhere near
o(1) in practice. The proof is asymptotic and non-effective at
computable ranges; the observed tail max ≈ 1.0006 is consistent with
the theorem but is not evidence for the Chebyshev step itself.
`proof.md` already labels the check as "not part of the proof",
which is the right framing.

## 3. Exposition gaps (non-fatal)

1. The inclusion {ω ≤ 4} ⊆ {|S − μ| ≥ μ − 4} uses S(x) ≤ ω(x) and
   μ > 4; both are available in the text (S ≤ ω is stated at
   definition; μ → ∞ follows from Mertens) but the one-line
   justification is omitted.
2. The passage from the two moment bounds to
   Σ (S − μ)² ≤ Xμ + o(Xμ) omits the expansion
   Σ S² − 2μ Σ S + ⌊X⌋μ² and the exact cancellation of Xμ² terms.
   This is the step a skeptical reader most needs to see (§1.4(e)).
3. Existence of a(n) / d_k(n) for all n is imported from OEIS
   without comment; one sentence (infinitely many x with ω(x) ≥ k,
   each automatically eligible) makes the note self-contained.

Suggested fix: insert those three one-liners. No mathematical change.

## 4. Bottom line

The theorem limsup a(n)/n ≤ 1, and its fixed-k generalization for
the d_k family, are **proved** by the argument in `proof.md`. The
unused-count lower bound, the ω-inequality direction, the
Turán–Kubilius second-moment bound, and the Chebyshev step all check
out under attack, including error-term signs. The numerical claims
are accurate as stated. The result is exactly the upper half of the
a(n) ~ n conjecture; nothing in the proof overreaches that scope.
