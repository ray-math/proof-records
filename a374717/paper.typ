#set page(paper:"a4",margin:2.2cm)
#set text(font:"New Computer Modern",size:11pt)
#set par(justify:true,leading:0.65em)
#show heading: set text(font:"New Computer Modern")
= De Vlieger's closed form for the greedy permutation A374717

_Hoechang Ray Kim_

== Abstract

Let $a$ be OEIS A374717, defined by $a(2^j)=2^j$ and, for
$n=2^j+k$ with $0<k<2^j$, $a(n)$ the least novel number of the
form $m a(k)$ with $m$ in ${"prime"(2^i): i>=0}$. De Vlieger
conjectured (OEIS comment, Aug 09 2024) the closed form
$a(n)=product_i q_i^(c_i)$, where $q_i="prime"(2^i)$ and $c_i$
counts the $1$'s in the binary expansion of $n-1$ having
exactly $i$ zeros in total in positions to their right. We
prove this formula. The permutation property of $a$ (that it
permutes A318400) is prior work and is not claimed here; it
also follows from the formula.

== 1. Statement

Let $q_i="prime"(2^i)$ for $i>=0$, so $q_0=2,q_1=3,q_2=7,q_3=19,
dots$ (the terms of A033844). The sequence A374717 is defined
by: $a(n)=n$ if $n$ is a power of $2$; otherwise, writing
$n=2^j+k$ with $2^j$ the greatest power of $2$ not exceeding
$n$ (so $0<k<2^j$), $a(n)$ is the least novel number of the
form $m a(k)$ with $m in {q_i:i>=0}$, "novel" meaning not
among $a(1),dots,a(n-1)$.

_Theorem (De Vlieger's formula)._ _For $n>=1$, let $c_i$ be the
number of $1$'s in the binary expansion of $n-1$ having exactly
$i$ zeros in total in positions to their right. Then_
$ a(n)=product_(i>=0) q_i^(c_i). $

== 2. Proof

Define $b(n)=product_i q_i^(c_i(n))$ by the right-hand side. We
show $b$ satisfies the same recursion as $a$; strong induction
then gives $a=b$ (the recursion determines each term from
earlier ones, and a least novel multiple always exists since
the candidates $q_i a(k)$ are infinitely many distinct values
and only finitely many are used).

Write the $1$-bit positions of $n-1$ in increasing order
$t_1<dots<t_s$ ($s="popcount"(n-1)$). The $r$-th $1$-bit has
$t_r-(r-1)$ zeros below it, so with $z_r=t_r-r+1$ we have
$c_i=\#\{r:z_r=i\}$ and $z_1<=dots<=z_s$.

_Lemma 1 (reconstruction)._ _$b$ is injective, and $n$ is
recovered from the exponent vector $(c_i)$: the multiset
${z_r}$ is read off from $(c_i)$ (the $q_i$ are distinct
primes, so unique factorisation recovers $(c_i)$ from $b(n)$),
then $t_r=z_r+r-1$ and $n=1+sum_r 2^(t_r)$. Conversely every
finitely supported exponent vector $(c_i)$ arises: take the
$z$-multiset with $c_i$ copies of $i$, sorted
$z_1<=dots<=z_s$; then $t_r=z_r+r-1$ is strictly increasing,
so the reconstructed number has $1$-bit positions exactly
$t_r$, each with $z_r$ zeros below it, and its $b$-value is
$product q_i^(c_i)$._

_Lemma 2 (one step)._ _If $n=2^j$ then $b(n)=n$. If $n=2^j+k$,
$0<k<2^j$, and $s="popcount"(k-1)$, then
$b(n)=q_(j-s) b(k)$._

Indeed $n-1=2^j+(k-1)$: the binary expansion of $n-1$ is that
of $k-1$ (using $<j$ bits) plus a top $1$-bit at position $j$.
The lower $1$-bits keep their zero-counts, and the top bit has
$j-s$ zeros below it. For $n=2^j$, $n-1$ is $j$ ones, all with
$0$ zeros below, so $b(n)=q_0^j=2^j=n$. #h(1fr) $square$

Now fix $n=2^j+k$ as above and assume $a(m)=b(m)$ for all
$m<n$ (strong induction). By Lemma 2 the candidate multiplier
is $q_(i_0)$, $i_0=j-s$, and $q_(i_0)b(k)=b(n)$, which by
Lemma 1 is novel (not equal to any $b(m)$, $m!=n$). It remains
to show every smaller multiplier $q_i$, $i<i_0$, gives a value
already used, i.e. $q_i b(k)=b(m)$ for some $m<n$. (The $q_i$
are strictly increasing, so "least novel $m$" means least such
index $i$.)

The exponent vector of $q_i b(k)$ is $(c_i(k))$ with one extra
$1$ in position $i$; equivalently its $z$-multiset is that of
$b(k)$ (coming from $k-1$) with $i$ inserted. By Lemma 1's
construction there is a unique index $m_i$ with
$b(m_i)=q_i b(k)$, namely $m_i=1+sum_r 2^(t'_r)$ where
$t'_r=z'_r+r-1$ for the sorted inserted list $z'$. We claim
$m_i<n$ for $i<i_0$.

Inserting $i$ into the $z$-list of $k$: entries $z_r<=i$ keep
their rank, entries $z_r>i$ move up one rank, so their bit
positions increase by $1$. Hence, with $u=\#\{r:z_r<=i\}$,
$ m_i-1=(k-1)+2^(i+u)+sum_(z_r>i)2^(t_r). $
The exponents appearing in $2^(i+u)+sum_(z_r>i)2^(t_r)$ are
distinct nonnegative integers: for $z_r>i$ we have $r>u$ and
$t_r=z_r+r-1>=i+u+1$. They are also all $<=j-1$: $t_r<=j-1$
since $k-1<2^j$, and if $i<i_0=j-s$ then $i+u<=i+s<j$. A sum
of distinct powers of two with exponents in ${0,dots,j-1}$ is
at most $2^j-1<2^j$. Therefore $m_i-1<(k-1)+2^j=n-1$, i.e.
$m_i<n$, for every $i<i_0$.

So all multipliers $q_i$ with $i<i_0$ give already-used values
$b(m_i)=a(m_i)$, $m_i<n$, while $q_(i_0)$ gives the novel
value $b(n)$. Hence the least novel multiple is
$q_(i_0)a(k)=b(n)$, i.e. $a(n)=b(n)$, completing the induction.
#h(1fr) $square$

_Remark._ Lemma 1 also shows $b$ is a bijection onto the
positive integers whose prime factors lie in ${q_i}$
(A318400): any such number's exponent vector $(c_i)$ comes
from the $z$-multiset with $c_i$ copies of $i$. This recovers
the permutation property, which is prior work (Left to Solve,
Lean proof accepted) and not claimed as new here.

== 3. Numerical check and novelty note

The greedy definition and the closed form agree for all
$n<=200000$ (independent implementations; first 64 terms match
OEIS). The formula is De Vlieger's (OEIS A374717 comment, Aug
09 2024); an equivalence proof was not found in OEIS, Left to
Solve (whose accepted proof covers only
injectivity/surjectivity), GitHub code search (2026-12-29:
`"A374717" "De Vlieger"` and `"oeis-a374717" formula` both 0
results; review issue lefttosolve2/open-math-agents#335978
explicitly calls the formula unproved), arXiv, Zenodo, Formal
Conjectures, or Palomar. "Not found", not "proved open".
