# A380756: proof of the self-inverse property and boundary formulas

Date: 2026-12-29. Level: paper proof + numerical verification. No Lean.
Novelty: at the level of "no proof found" (see novelty.md). Permutativity is a prior result
(a Lean proof accepted at Left to Solve) and is not claimed.
This version incorporates the points raised in the adversarial verification (verify.md).

## Statement

Let z(n) = the number of zeros in the binary expansion of n. Let a(n) be the smallest
positive integer m not yet seen such that gcd(m,n)=1 and z(m)=z(n) (OEIS A380756).

1. a(a(n)) = n for all n>=1.
2. If k>=1, then a(2^k) = 2^(k+1)+1.
3. If k>1, then a(2^k+1) = 2^(k-1).

## Preparation: existence of candidates

For each n, there are infinitely many m with R(n,m) := [gcd(n,m)=1 and z(m)=z(n)].
Write n = 2^e u (u odd) and z = z(n). If t is a positive multiple of φ(u), then
m_t = (2^t-1)2^(z+1)+1 has binary expansion consisting of t ones, z zeros, and one one
(1^t 0^z 1), so z(m_t)=z. Also 2^t≡1 (mod u), so m_t≡1 (mod u)
(trivial if u=1), giving gcd(m_t,u)=1, and m_t is odd, so gcd(m_t,n)=1.
Letting t grow gives infinitely many distinct candidates, so a is defined for all n,
and by definition the values of a are distinct (injectivity).

## General lemma (symmetric relation)

Let R be a symmetric relation on the positive integers such that for each n there are
infinitely many m with R(n,m). Define a(n) to be the smallest m not yet seen as a value
with R(n,m). Then a(a(n))=n.

Proof. We show a(a(s))=s by strong induction on s. Inductive hypothesis: a(a(j))=j for all
j<s. Let m=a(s).

If s=a(j) for some j<s, then by the inductive hypothesis a(s)=j, so a(a(s))=a(j)=s.
Otherwise s has not appeared before index s. If m=s we are done, so assume m≠s.

We show that s has not appeared before index m either. Suppose a(j)=s for some j<m:
j<s contradicts the assumption, j=s contradicts m≠s, and if s<j<m then j had not
appeared before s (if it had, a(i)=j for some i<s, and the inductive hypothesis gives
a(j)=i, but a(j)=s, so i=s, a contradiction), and since R(s,j) holds by symmetry,
m=a(s)<=j<m, a contradiction.

Hence at step m, s is an unused candidate and R(m,s) holds, so a(m)<=s.
If a(m)=t<s, then the inductive hypothesis gives a(a(t))=t=a(m), so by injectivity
a(t)=m, meaning m already appeared at index t<s, contradicting a(s)=m (the choice of
an unused value). Therefore a(m)=s, i.e. a(a(s))=s. ∎

## Application

R(n,m) = [gcd(n,m)=1 and z(n)=z(m)] is symmetric and the existence of candidates was
shown above, so a(a(n))=n.

## Boundary formulas

z(2^k)=k (k>=1). A candidate m has z(m)=k and gcd(m,2^k)=1, i.e. m is odd.
If m≠1 and its binary length is L, then the leading 1 and the trailing 1 are in
different positions and there are k zeros, so L>=k+2, hence m>=2^(L-1)+1>=2^(k+1)+1,
with equality only for the binary number 1 0^k 1. This value cannot appear before 2^k:
if a(j)=2^(k+1)+1 for some j<2^k, then z(j)=k, but j<2^k has binary length at most k,
so z(j)<=k-1, a contradiction. Therefore a(2^k)=2^(k+1)+1.
The third formula follows from the self-inverse property: a(2^(k+1)+1)=2^k (k>=1),
and reindexing gives a(2^k+1)=2^(k-1) for k>1. The ranges are sharp (a(1)=1, a(3)=7). ∎

## Numerical verification

verify.py: computed for n<=50000; the first terms are 1,5,7,9,2,11,3,17,4,19;
0 violations of the self-inverse property in the cases where a(n)<=50000, and the
boundary formulas checked for k<=15.
An independent reimplementation (in C, n<=120000) confirmed 0 violations of the
self-inverse property for all n<=50000 (verify.md).
