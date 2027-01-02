# No composite simultaneous jump of length 8 in the squarefree or low-multiplicity cases

Date: 2027-01-02

## Statement

Let \(\varphi\) be the totient function, let \(\sigma\) be the sum-of-divisors
function, and let \(\Omega(t)\) count prime factors with multiplicity.

**Theorem.** There are no composite integers \(n\) and \(n+8\) satisfying

\[
\varphi(n+8)=\varphi(n)+8,
\qquad
\sigma(n+8)=\sigma(n)+8
\tag{1}
\]

if either

1. \(n\) and \(n+8\) are both squarefree, or
2. \(\Omega(n)\le 3\) and \(\Omega(n+8)\le 3\).

The jump-length \(12\) composite solutions form OEIS A056777, where the
recorded prime-quadruple conjecture says that every term should come from
primes \(p,p+2,p+6,p+8\) through \(n=p(p+8)\), \(n+12=(p+2)(p+6)\). The present
note concerns the smaller jump length \(8\), in the two restricted classes
above. It does not settle jump length \(8\) in full generality, and it does not
settle the jump-length \(12\) conjecture.

## Invariants

Put

\[
s(t)=\sigma(t)-t,\qquad c(t)=t-\varphi(t),\qquad
D(t)=\frac{\sigma(t)+\varphi(t)}2-t=\frac{s(t)-c(t)}2.
\]

Equations (1) are equivalent to

\[
s(n+8)=s(n),\qquad c(n+8)=c(n),
\tag{2}
\]

and they also imply \(D(n+8)=D(n)\).

For squarefree \(t\) with distinct prime factors \(p_1,\dots,p_k\), write
\(e_j\) for the \(j\)-th elementary symmetric function of the \(p_i\). Since

\[
\sigma(t)=\prod_i(p_i+1),\qquad \varphi(t)=\prod_i(p_i-1),
\]

expanding the two products gives

\[
D(t)=\sum_{\substack{j<k\\ j\equiv k\pmod 2}} e_j.
\tag{3}
\]

In particular:

- if \(k=2\), then \(D(t)=1\);
- if \(k=3\), then \(D(t)=p_1+p_2+p_3\);
- if \(k\ge 3\), then \(D(t)>1\).

Thus, in a squarefree solution of (1), either both numbers are products of two
distinct primes, or both have at least three distinct prime factors.

## Two preliminary exclusions

### Squarefree semiprimes

There is no solution of (1) with both \(n\) and \(n+8\) squarefree semiprimes.

Indeed, \(n\) and \(n+8\) have the same parity. If both are even, write
\(n=2q\) and \(n+8=2q'\) with \(q,q'\) odd primes. Then
\(\varphi(n+8)-\varphi(n)=(q'-1)-(q-1)=q'-q=4\), not \(8\).

So both are odd semiprimes, say \(n=pq\) and \(n+8=p'q'\) with \(p<q\) and
\(p'<q'\). Equality of \(s\)-values, or of \(c\)-values, gives

\[
p+q=p'+q'.
\]

Put \(u=q-p\) and \(v=q'-p'\). From
\((p+q)^2-4n=u^2\) and \((p'+q')^2-4(n+8)=v^2\), we get
\(u^2-v^2=32\). Here \(u,v\) are positive even integers. Writing \(u=2a\),
\(v=2b\) gives \((a-b)(a+b)=8\), hence \((a,b)=(3,1)\). Therefore

\[
(p,p',q',q)=(p,p+2,p+4,p+6).
\]

But \(p,p+2,p+4\) cover all residue classes modulo \(3\). If \(p>3\), one of
them is a multiple of \(3\) larger than \(3\); if \(p=3\), then \(q=9\), not
prime. This contradiction proves the claim.

### Products of three distinct odd primes

There is no solution of (1) with both \(n\) and \(n+8\) products of three
distinct odd primes.

Write the two prime triples with elementary symmetric functions
\(e_1,e_2,e_3\) and \(e_1',e_2',e_3'\). For a triple product \(t\),

\[
D(t)=e_1,\qquad \frac{\sigma(t)-\varphi(t)}2=e_2+1.
\]

Hence (1) implies \(e_1=e_1'\) and \(e_2=e_2'\).

Let \(p\) be the smallest prime occurring in either triple. If \(p\) occurs in
both triples, equality of \(e_1\) and \(e_2\) forces the remaining two primes
to have the same sum and product in both triples, so the triples are equal,
contradicting \(n+8>n\).

If \(p\) occurs only in the upper triple \(n+8\), write every prime in the two
triples as \(p\) plus an offset. The offsets in the upper triple are
\(0<u<v\), and the offsets in the lower triple are \(0<x<y<z\); all offsets are
even because all primes are odd. Equality of \(e_1\) says the offset sums are
equal, and then equality of \(e_2\) says the pairwise offset sums are equal.
Expanding the two products relative to \(p\) therefore gives

\[
n-(n+8)=xyz>0,
\]

impossible.

Thus \(p\) occurs only in the lower triple. The upper triple is then

\[
p+b,\qquad p+c,\qquad p+f,
\qquad 0<b<c<f,
\]

with \(b,c,f\) distinct positive even integers. The same expansion, using
\(e_1=e_1'\) and \(e_2=e_2'\), gives

\[
8=(n+8)-n=bcf.
\]

But \(bcf\ge 2\cdot4\cdot6=48\), a contradiction.

## Proof in the squarefree case

Assume \(n\) and \(n+8\) are squarefree composite and satisfy (1). By (3) and
equality of \(D\)-values, either both are semiprimes or both have at least
three distinct prime factors. The semiprime case is excluded above.

Suppose both have at least three distinct prime factors. If both are even,
each is twice an odd squarefree integer, so each \(\sigma\)-value is divisible
by \(\sigma(2)=3\). Their difference cannot be \(8\).

Hence both are odd. Let their numbers of distinct prime factors be \(k\) and
\(k'\), with \(k,k'\ge3\).

If \(k,k'\ge4\), then for each of \(n,n+8\), both \(\varphi\) and \(\sigma\)
are products of at least four even factors \(p_i-1\) or \(p_i+1\), so both are
divisible by \(16\). Their differences cannot be \(8\).

If one of \(k,k'\) is at least \(4\) and the other equals \(3\), then on the
side with at least four prime factors, \(v_2(\varphi)\) and \(v_2(\sigma)\)
are both at least \(4\). Since both differences in (1) have \(2\)-adic
valuation exactly \(3\), the three-prime side \(t\) must satisfy

\[
v_2(\varphi(t))=v_2(\sigma(t))=3.
\]

But for every odd prime \(p\),

\[
v_2(p-1)+v_2(p+1)\ge3,
\]

because one of \(p-1,p+1\) is divisible by \(4\) and the other is even.
Summing over the three primes dividing \(t\) gives
\(v_2(\varphi(t))+v_2(\sigma(t))\ge9\), not \(6\), a contradiction.

The remaining case is \(k=k'=3\), excluded by the three-distinct-odd-primes
argument above. This proves part 1 of the theorem.

## Proof when \(\Omega(n),\Omega(n+8)\le3\)

Now assume \(n,n+8\) are composite, satisfy (1), and have
\(\Omega(n),\Omega(n+8)\le3\). The possible factorization patterns, with the
corresponding \(D\)- and \(c\)-values, are:

\[
\begin{array}{c|c|c}
t & D(t) & c(t)\\ \hline
p^2 & \frac12 & p\\
pq\ (p\ne q) & 1 & p+q-1\\
p^3 & \frac{p+1}{2} & p^2\\
p^2q\ (p\ne q) & \frac{2p+q+1}{2} & p(p+q-1)\\
abc\ \text{distinct primes} & a+b+c & ab+ac+bc-(a+b+c)+1
\end{array}
\]

In the \(p^2q\) row, \(p\) is the squared prime. These formulas follow directly
from multiplicativity of \(\varphi\) and \(\sigma\).

The \(\Omega=2\) patterns have \(D\le1\), while the \(\Omega=3\) patterns have
\(D>1\). Since \(D(n)=D(n+8)\), there is no mixed \(\Omega=2\) versus
\(\Omega=3\) solution.

If both sides have \(\Omega=2\), the possibilities are \(p^2\) versus \(q^2\),
\(p^2\) versus a squarefree semiprime, or two squarefree semiprimes. The
middle possibility is excluded by \(D\)-values. Prime squares cannot differ by
\(8\): \((q-p)(q+p)=8\) has no solution in primes \(p<q\). Two squarefree
semiprimes are excluded above.

It remains to consider \(\Omega=3\) on both sides.

### Prime cubes

Two prime cubes cannot satisfy (1), since equality of \(c\)-values would give
the same prime on both sides.

If \(r^3\) is paired with \(p^2q\), equality of \(D\)-values gives

\[
\frac{r+1}{2}=\frac{2p+q+1}{2},
\qquad r=2p+q.
\]

Equality of \(c\)-values would require \(r^2=p(p+q-1)\), impossible because
\(r>p\) and \(r>p+q-1\).

If \(r^3\) is paired with a distinct-prime triple \(abc\), put
\(S=a+b+c\). Equality of \(D\)-values gives \(r=2S-1\). Equality of
\(c\)-values would give

\[
r^2=ab+ac+bc-S+1\le \frac{S^2}{3},
\]

using \(ab+ac+bc\le S^2/3\) and \(S\ge10\). This is impossible for
\(r=2S-1\).

### Two numbers of the form \(p^2q\)

Suppose the two sides are \(p^2q\) and \(r^2s\), with \(p\ne q\) and \(r\ne s\).
Equality of \(D\)-values gives

\[
2p+q=2r+s.
\tag{4}
\]

Equality of \(c\)-values gives

\[
p(p+q-1)=r(r+s-1).
\tag{5}
\]

Substituting \(s=2p+q-2r\) from (4) into (5) and factoring gives

\[
0=(p-r)(p+q-r-1).
\]

If \(p=r\), then \(q=s\) by (4), so the two numbers are equal. Otherwise
\(r=p+q-1\), and then (4) gives \(s=2-q\le0\), impossible. Thus no two
distinct numbers of this form even have the same \(s\)- and \(c\)-values.

### Triple versus triple

This is included in the squarefree case already proved.

### \(p^2q\) versus a distinct-prime triple

Let the triple be \(a<b<c\), with

\[
S=a+b+c,\qquad e_2=ab+ac+bc.
\]

Equality of \(D\)- and \(c\)-values gives

\[
S=\frac{2p+q+1}{2},
\qquad
p(p+q-1)=e_2-S+1.
\tag{6}
\]

Eliminating \(q=2S-2p-1\) gives

\[
e_2=(2p+1)S-(p+1)^2.
\tag{7}
\]

If \(p=2\), then \(p^2q=4q\) is even, so the triple is even and has the form
\(2,b,c\) with \(b,c\) odd distinct primes. Equation (7) becomes
\(e_2=5S-9\), hence

\[
bc=3(b+c)+1,
\qquad
(b-3)(c-3)=10.
\]

But \(b-3\) and \(c-3\) are even, so their product is divisible by \(4\),
whereas \(10\) is not. Contradiction.

Now let \(p\) be odd. If \(q=2\) then \(D=(2p+3)/2\) is a half-integer,
which cannot equal the integer \(S\); hence \(q\) is odd too, and then the
triple is odd. We use

\[
e_2\le\frac{S^2}{3}
\tag{8}
\]

and

\[
abc\le\frac{e_2^2}{3S},
\tag{9}
\]

where (9) follows from
\((ab+bc+ca)^2\ge3abc(a+b+c)\).

From (7) and (8),

\[
S^2-3(2p+1)S+3(p+1)^2\ge0.
\tag{10}
\]

Also \(q=2S-2p-1>0\), so \(S>p\). The quadratic in (10) is negative at
\(S=p\) and at \(S=5p\) for \(p\ge3\); therefore \(S>5p\).

We show that

\[
\frac{e_2^2}{3S}\le p^2q-9,
\tag{11}
\]

which with (9) forces \(p^2q-abc\ge9\), contradicting the fact that the two
numbers differ by \(8\). Using \(q=2S-2p-1\) and (7), inequality (11) is
equivalent to \(G(S)\ge0\), where

\[
G(S)=3S(p^2q-9)-e_2^2.
\]

Writing \(S=5p+u\) with \(u>0\), expansion gives

\[
\begin{aligned}
G={}&(2p^2-4p-1)u^2
 +(18p^3-33p^2-2p-25)u\\
 &+39p^4-69p^3+9p^2-129p-1.
\end{aligned}
\tag{12}
\]

For \(p\ge3\), all three coefficients are positive: the first is at least
\(5\) and increasing; the second is at least \(158\) at \(p=3\) and increasing;
and the constant term satisfies

\[
39p^4-69p^3+9p^2-129p-1
=p^2(39p^2-69p+9)-129p-1>0,
\]

since \(39p^2-69p+9\ge153\) for \(p\ge3\). Hence \(G>0\), proving (11) and
completing the \(\Omega\le3\) case.

This completes the proof of the theorem.

## Computational certificate and adversarial checks

The accompanying `certificate.py` is self-contained and uses only the Python
standard library. It:

- sieves \(\varphi\), \(\sigma\), \(\Omega\), primality, and squarefreeness up
  to \(10^6\);
- verifies that there are no composite jump-length \(8\) solutions with
  \(n\le10^6\), in either restricted class or in general;
- checks nearby jump lengths as sanity controls, including the jump-length
  \(12\) solutions \(65,209,11009,38009,680609\) up to \(10^6\), the
  jump-length \(16\) solution \(39\), and the three-prime jump-length \(320\)
  solution \(7337\);
- verifies the \(D\)- and \(c\)-formulas in the pattern table by direct divisor
  enumeration on generated pattern examples;
- verifies the two algebra identities used above, namely the factorization in
  the \(p^2q\) versus \(r^2s\) case and the expansion (12), by substitution
  over ranges of integer parameters.

The proof was checked adversarially for the following points: equality cases
in \(D(t)=1\) for squarefree \(t\); the even semiprime case; the modulo \(3\)
obstruction for even squarefree numbers with at least three prime factors; the
mixed \(k\ge4\) versus \(k=3\) \(2\)-adic case; the offset-product argument for
triples, including the case where the smallest prime lies in the upper triple;
the \(p=2\) subcase in \(p^2q\) versus a triple; and the sign and positivity of
all coefficients in (12). No counterexample or missing case was found. The
computation is a check only; the theorem is proved analytically for all \(n\),
with no finite-range seam.

## Novelty checks

Novelty claim: no proof found in sources checked on 2027-01-02.

### Round 1, before the proof was packaged

- OEIS A056777, https://oeis.org/A056777 — checked directly on 2027-01-02.
  It records composite jump-length \(12\) solutions, the prime-quadruple
  conjecture, verification up to \(10^{12}\), and a link to the squarefree
  simultaneous-jump preprint. It does not state the jump-length \(8\)
  exclusions proved here.
- Sister OEIS entries A007530 and A383393 were identified through the
  A056777 context and the squarefree simultaneous-jump literature on
  2027-01-02: A007530 concerns prime quadruplets, and A383393 concerns the
  three-prime jump-length \(320\) family. Neither gives a jump-length \(8\)
  classification.
- Left to Solve searches for A056777 and for simultaneous totient/divisor-sum
  jumps were run on 2027-01-02. No entry for the present jump-length \(8\)
  statement was found; the search result set contained no such page.
- arXiv:2612.11267, https://arxiv.org/html/2612.11267v1 — checked on
  2027-01-02. It characterizes squarefree composite simultaneous jumps when
  \(8\nmid h\), resolves the squarefree jump-length \(12\) case, and
  characterizes jumps between products of three distinct primes, giving
  \(32\mid h\) and \(h\ge320\) there. It does not state the squarefree
  \(h=8\) exclusion or the \(\Omega\le3\) exclusion proved here.
- arXiv:2606.10331, https://arxiv.org/html/2606.10331v4 — checked on
  2027-01-02. It treats jump length \(12\), proves the squarefree-semiprime
  case and that no solution is a prime power, and searches to \(10^{12}\). It
  does not treat jump length \(8\).
- Zenodo records https://zenodo.org/records/24702598 and
  https://zenodo.org/records/24770888 — checked on 2027-01-02. Both concern
  partial results for the jump-length \(12\) prime-quadruple conjecture and
  state that the full problem remains open. Neither states the present
  jump-length \(8\) result.
- Exact-phrase searches for \(\varphi(n+8)=\varphi(n)+8\) together with the
  corresponding \(\sigma\)-equation, and for squarefree \(h=8\) simultaneous
  jumps, were run on 2027-01-02. No source stating the present theorem was
  found.
- Searches of SSRN, isitsolved, and formal-conjecture indexes for A056777 and
  the prime-quadruple conjecture were run on 2027-01-02. The formal-conjecture
  index listing found shows the A056777 prime-quadruple statement as open; no
  jump-length \(8\) proof was found.
- Framing literature check on 2027-01-02: the general squarefree theorem in
  arXiv:2612.11267 explicitly excludes jumps divisible by \(8\) from its main
  characterization, and its three-prime theorem covers only the case where
  both sides have exactly three distinct prime factors. The present theorem
  is therefore not a direct special case of those stated results.

### Round 2, before finishing

- Repeated exact searches on 2027-01-02 for \(h=8\) simultaneous jumps,
  \(\Omega(n)\) with \(n+8\) in the \(\varphi\)- and \(\sigma\)-jump equations,
  A056777 with \(h=8\), and the arXiv:2612.11267 title together with jumps
  divisible by \(8\). The results returned the same jump-length \(12\) and
  squarefree \(8\nmid h\) literature, with no statement of the present
  squarefree \(h=8\) or \(\Omega\le3\) exclusions.
- The OEIS A056777 page and the arXiv:2612.11267 abstract/theorem statements
  were rechecked against the theorem above on 2027-01-02. The recorded open
  problem remains the full jump-length \(12\) prime-quadruple conjecture; the
  present result is a restricted jump-length \(8\) exclusion.

## What remains open

The full jump-length \(8\) problem remains open: a hypothetical composite
solution would have to be non-squarefree on at least one side and have
\(\Omega\ge4\) on at least one side. The full jump-length \(12\)
prime-quadruple conjecture also remains open in general.
