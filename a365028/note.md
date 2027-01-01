# Two parameterised binomial-sum identities from OEIS A365028

Date: 2027-01-01

## 1. Statement and scope

OEIS A365028 defines
$a(n)=\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{n+k-1}{n}\binom{3n+k-1}{n}$
and, after two comparison identities, records with the wording
"it appears" the two general identities

$$\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{xn+k-1}{n}\binom{(x+1)n+k-1}{n}
=\frac{x}{x+1}\binom{(x+1)n}{n}\binom{2n}{n}\qquad(x\ne-1) \tag{1}$$

and, for arbitrary $x$ and $y$,

$$\sum_{k=0}^{2n}(-1)^{k}\binom{2n}{k}\binom{xn+k-1}{n}\binom{yn+k-1}{n}
=\binom{2n}{n}. \tag{2}$$

Throughout, $\binom{z}{m}=z(z-1)\cdots(z-m+1)/m!$ for an integer
$m\ge 0$ (with $\binom{z}{0}=1$) is the generalised binomial coefficient,
a polynomial in $z$ of degree $m$.

Two domain points are essential and are proved below:

- In (1) one needs $n\ge 1$. For $n=0$ the left side is $1$, while the
  right side is $x/(x+1)$, so the displayed form fails at $n=0$.
  A polynomial form of (1), valid also at $n=0$, is given in Theorem 1.
- The case $x=0$ of (1) is included: both sides are $0$ for $n\ge 1$.

This note proves (1) and (2), in fact in stronger forms with arbitrary
parameters $a$ and $b$ in place of $xn$ and $yn$ (Theorems 1 and 2).
It does **not** prove, and does not claim, the supercongruence
$a(np^r)\equiv a(np^{r-1})\pmod{p^{3r}}$ conjectured in the same entry
for the sequence $a(n)$ itself, nor the multi-parameter supercongruence
generalisation recorded there. Those are separate statements about a
different sum (with $3n+k-1$ in place of $2n+k-1$).

## 2. Finite differences

For a function $f$ put $(\Delta f)(k)=f(k+1)-f(k)$. Induction on $m$
using Pascal's rule gives, for every integer $m\ge 0$,

$$\Delta^m f(0)=\sum_{k=0}^{m}(-1)^{m-k}\binom{m}{k}f(k). \tag{3}$$

Since $(-1)^{m-k}=(-1)^{m+k}$, the alternating sums in (1) and (2) are
exactly $\Delta^n Q(0)$ and $\Delta^{2n}P(0)$ for the polynomials
$Q$ and $P$ defined below.

Write $t^{\overline{m}}=t(t+1)\cdots(t+m-1)$ for the rising factorial
($t^{\overline{0}}=1$).

**Lemma 1.** For an integer $m\ge 1$ and any constant $c$, as a function
of $k$,
$$\Delta\bigl((k+c)^{\overline{m}}\bigr)=m\,(k+c+1)^{\overline{m-1}}.$$

*Proof.* With $t=k+c$, the difference is
$(t+1)^{\overline{m}}-t^{\overline{m}}
=(t+1)\cdots(t+m-1)\bigl[(t+m)-t\bigr]
=m\,(t+1)^{\overline{m-1}}$. $\square$

**Lemma 2.** If $P$ is a polynomial of degree $d\ge 1$ with leading
coefficient $c$, then $\Delta P$ has degree $d-1$ and leading
coefficient $dc$. In particular $\Delta^d P$ is the constant $d!\,c$.

*Proof.* It suffices to check monomials: $\Delta k^d=(k+1)^d-k^d
=dk^{d-1}+\text{(lower terms)}$, and $\Delta$ lowers the degree of every
lower-degree term by at least one (or kills constants). Iterating gives
$\Delta^d P=d!\,c$. $\square$

Both lemmas are classical finite-difference facts; they are the
framing results behind the proof, and no novelty is claimed for them.

## 3. Proof of the first identity

**Theorem 1.** For every integer $n\ge 0$ and every complex number $a$,
$$\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{a+k-1}{n}\binom{a+n+k-1}{n}
=\binom{2n}{n}\binom{a+n-1}{n}. \tag{4}$$

*Proof.* Let $Q(k)=\binom{a+k-1}{n}\binom{a+n+k-1}{n}$. Expanding the two
generalised binomial coefficients,

$$\binom{a+k-1}{n}=\frac{(a+k-n)(a+k-n+1)\cdots(a+k-1)}{n!},$$
$$\binom{a+n+k-1}{n}=\frac{(a+k)(a+k+1)\cdots(a+k+n-1)}{n!}.$$

The $2n$ numerator factors are consecutive, so

$$Q(k)=\frac{1}{(n!)^2}\,(k+a-n)^{\overline{2n}}. \tag{5}$$

By (3) the left side of (4) is $\Delta^n Q(0)$. Apply Lemma 1
$n$ times to (5): each application lowers the rising-factorial length
by one, shifts the starting point up by one, and multiplies by the
current length. After $n$ steps the multiplier is
$(2n)(2n-1)\cdots(n+1)=(2n)!/n!$ and the starting point is $k+a$, so

$$\Delta^n Q(k)=\frac{1}{(n!)^2}\cdot\frac{(2n)!}{n!}\,(k+a)^{\overline{n}}.$$

At $k=0$, using $(a)^{\overline{n}}/n!=\binom{a+n-1}{n}$,

$$\Delta^n Q(0)=\frac{(2n)!}{(n!)^2}\binom{a+n-1}{n}
=\binom{2n}{n}\binom{a+n-1}{n},$$

which is (4). $\square$

*Derivation of (1).* Take $a=xn$ in (4), with $n\ge 1$. It remains to show
$\binom{xn+n-1}{n}=\frac{x}{x+1}\binom{(x+1)n}{n}$ for $x\ne-1$.
If $x=0$, the left side is $\binom{n-1}{n}=0$ (a factor $0$ occurs in the
numerator, since $n\ge 1$) and the right side is $0$. If $x\ne 0,-1$,
compare numerator factor lists:
$\binom{(x+1)n}{n}$ has factors $xn+n,\,xn+n-1,\,\dots,\,xn+1$, while
$\binom{xn+n-1}{n}$ has factors $xn+n-1,\,\dots,\,xn+1,\,xn$.
All factors except the first of the former and the last of the latter
coincide, so their ratio is $(xn+n)/(xn)=(x+1)/x$, giving the claim.
This proves (1) for $n\ge 1$, $x\ne-1$. $\square$

Remarks. (i) At $n=0$, (4) reads $1=1$, while (1) fails, as noted in
Section 1; hence $n\ge 1$ is the correct domain for the displayed form.
(ii) The special case $x=1$, $n\ge 1$, of (1) is
$\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{n+k-1}{n}\binom{2n+k-1}{n}
=\tfrac12\binom{2n}{n}^2$, which is already recorded as a formula in
OEIS A002894; no novelty is claimed for that case. The content here is
the general parameter (and the arbitrary-$a$ form (4)).

## 4. Proof of the second identity

**Theorem 2.** For every integer $n\ge 0$ and all complex numbers
$a$ and $b$,
$$\sum_{k=0}^{2n}(-1)^{k}\binom{2n}{k}\binom{a+k-1}{n}\binom{b+k-1}{n}
=\binom{2n}{n}. \tag{6}$$

*Proof.* Let $P(k)=\binom{a+k-1}{n}\binom{b+k-1}{n}$. Each factor is a
polynomial in $k$ of degree $n$ with leading coefficient $1/n!$, so $P$
has degree $2n$ and leading coefficient $1/(n!)^2$ (for $n=0$, $P\equiv1$
and both sides of (6) are $1$). By (3) with $m=2n$, and
$(-1)^{2n-k}=(-1)^k$, the left side of (6) is $\Delta^{2n}P(0)$.
By Lemma 2 this equals $(2n)!\cdot 1/(n!)^2=\binom{2n}{n}$. $\square$

Taking $a=xn$ and $b=yn$ gives (2) for arbitrary $x,y$ and $n\ge 0$.
Note the right side is independent of $a$ and $b$: only the degree and
leading coefficient of $P$ matter. The special case $x=1$, $y=2$ is the
second comparison identity in the entry.

## 5. Adversarial checks

- Edge case $n=0$: (1) in displayed form is false ($1\ne x/(x+1)$ in
  general); the domain was corrected to $n\ge 1$, with (4) as the form
  valid at $n=0$. (2) and (6) hold at $n=0$.
- Edge case $x=0$ in (1): both sides $0$ for $n\ge 1$; the ratio argument
  in the derivation divides by $x$, so $x=0$ was checked separately.
- Excluded value $x=-1$ in (1): the right side is undefined; the
  polynomial identity $(x+1)\binom{xn+n-1}{n}=x\binom{(x+1)n}{n}$ behind
  it holds for all $x$, but no claim is made for the divided form at
  $x=-1$.
- Signs: (3) was checked against the signs in (1) and (2) explicitly,
  using $(-1)^{m-k}=(-1)^{m+k}$ and $(-1)^{2n-k}=(-1)^k$.
- Constants: the multiplier in Theorem 1 is
  $(2n)(2n-1)\cdots(n+1)=(2n)!/n!$, and the final constant
  $(2n)!/(n!)^2$ was verified against small values, e.g. $n=2$, $x=1$:
  the sum is $18=\tfrac12\binom{4}{2}^2$; $n=3$, $x=1$: the sum is
  $200=\tfrac12\binom{6}{3}^2$; $n=6$, $x=1$: the sum is
  $426888=\tfrac12\binom{12}{6}^2$.
- Lemma hypotheses inside the needed range: Lemma 1 is applied only
  with lengths $m=2n,2n-1,\dots,n+1\ge 1$; Lemma 2 only to the exact
  degree $2n$ (with $n=0$ handled separately). No division by a
  parameter occurs except $x$ and $x+1$ in deriving (1), handled above.
- Independent computation: `certificate.py` evaluates both sides with
  exact rational arithmetic for many integer, half-integer, negative and
  zero parameters, recomputes the sums by a second method (iterated
  finite-difference table) for a subset, and checks the $n=0$ failure of
  the displayed form (1). It is a sanity check only; the proof above is
  complete without it.

## 6. Novelty check (performed 2027-01-01, before and after the proof)

The claim is only: no proof of the general-parameter identities (1),
(2) — equivalently (4), (6) — was found in the sources below. The
method is classical, and a short proof is exactly the kind that may
already exist unindexed, so novelty is stated at that level only.

1. OEIS A365028 entry itself, opened directly (internal format,
   revision of 22 February 2026): the identities are stated with
   "it appears", with no proof, reference, or link for them. The entry's
   links concern the separate supercongruence. No proof found there.
2. Left to Solve entry page for A365028, opened directly: it tracks the
   supercongruence for $a(n)$ (a different statement), records an
   accepted Lean proof of that supercongruence, at least two attempts,
   and no reduction to the identities (1)–(2). It does not address
   (1)–(2).
3. Sister/cross-referenced OEIS entries A000984 (central binomial
   coefficients) and A002894 (their squares), opened directly:
   A002894 already records the $x=1$ case of (1) as a formula
   ($2\sum_{k=0}^{n}(-1)^{n+k}\binom{n}{k}\binom{n+k-1}{n}
   \binom{2n+k-1}{n}=\binom{2n}{n}^2$ for $n\ge 1$), so that case is
   not new. Neither entry states the general-parameter forms.
   The b-file linked from A365028 tabulates $a(n)$, which is not the
   subject of this record.
4. Preprint searches by identifier and key phrases on 2027-01-01:
   Zenodo search for the identifier returned no results; arXiv and SSRN
   site searches returned no relevant item. A general web search for
   the identifier did return work on the entry's supercongruence
   (including a 2026 preprint proving that supercongruence and part of
   its generalisation); it does not state or prove (1)–(2), and the
   comparison identities there are explicitly distinguished from the
   named sequence. No proof of (1)–(2) found.
5. isitsolved and contributor records: web search combining isitsolved with
   the identifier returned no item for these identities; search by the
   entry contributor's name together with the identifier and "binomial
   identity" returned the entry itself and unrelated conjectures by the
   same contributor, no proof of (1)–(2).
6. Framing literature: the general finite-difference facts (Lemmas 1–2)
   are classical textbook material (finite calculus / Newton series),
   and they essentially contain (2) once the degree observation is made,
   and (1) once the consecutive-factor observation (5) is made. So the
   identities are immediate corollaries of known general theorems; what
   was not found is a prior statement/proof of these specific
   parameterised identities beyond the $x=1$ case in A002894.
7. Formal Conjectures / Palomar / GitHub: searches by identifier
   returned no Formal Conjectures or Palomar item for (1)–(2); GitHub
   search by identifier returned material on the supercongruence and on
   neighbouring entries, no proof of (1)–(2).
8. Exact-value searches: searching the exact value $426888$ (the
   $n=6$, $x=1$ value) with and without the identifier returned no
   source stating the general identity; with the identifier it returned
   only the entry itself.

Limits: these are web searches, not exhaustive database queries;
unindexed or differently phrased prior proofs, and private submissions,
cannot be ruled out. Given point 6, the honest assessment is that this
is a small, elementary result: it closes the "it appears" wording for
two identities in the entry, with a one-observation proof each, and the
arbitrary-parameter forms (4) and (6) are marginally more general than
what was asked. It is not a contribution to the entry's
supercongruence, which is a separate and substantially harder statement.

## 7. Certificate

`certificate.py` (Python 3, standard library only) verifies, with exact
rational arithmetic: Theorem 1 for $0\le n\le 30$ and a range of rational
$a$ (including $0$, negative, and half-integer values); identity (1) for
$1\le n\le 30$ and rational $x\ne-1$ (including $x=0$); Theorem 2 and
identity (2) for $0\le n\le 25$ and rational $a,b$ resp. $x,y$; the
$n=0$ failure of the displayed form (1); and, independently, the same
sums recomputed via iterated finite-difference tables for small $n$.
It prints PASS on success. This is a sanity check; the proof is in
Sections 2–4.
