# Two parameterised binomial-sum identities from OEIS A365028

Hoechang Ray Kim, 2027-01-01.

Result: The two general binomial-sum identities recorded in OEIS A365028
with the wording "it appears" are proved, in a stronger form with
arbitrary parameters. For integers $n\ge 1$ and $x\ne -1$,

$$\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{xn+k-1}{n}\binom{(x+1)n+k-1}{n}
=\frac{x}{x+1}\binom{(x+1)n}{n}\binom{2n}{n},$$

and for integers $n\ge 0$ and arbitrary $x,y$,

$$\sum_{k=0}^{2n}(-1)^{k}\binom{2n}{k}\binom{xn+k-1}{n}\binom{yn+k-1}{n}
=\binom{2n}{n}.$$

Here $\binom{z}{n}=z(z-1)\cdots(z-n+1)/n!$ is the generalised binomial
coefficient. This record does not address the supercongruence conjectured
for the A365028 sequence itself, nor its multi-parameter generalisation.

Novelty level: No proof of the general-parameter identities was found in
the sources checked on 2027-01-01 (listed in `note.md`). This is a
"no proof found in sources checked" statement, not a guarantee of being
first. The special case $x=1$ of the first identity is already recorded
as a formula in OEIS A002894, and the proof method (finite differences of
polynomials) is classical, so the result is small.

Verification method: Complete paper proof in `note.md` by finite
differences; `certificate.py` is an exact-arithmetic sanity check over a
finite range of parameters, including edge cases, and prints PASS.
