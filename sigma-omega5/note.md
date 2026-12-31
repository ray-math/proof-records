# Squarefree solutions of $\sigma(n)=a\varphi(n)$ with $\omega(n)=5$, for $a=2$ and $a=3$

Date: 2026-12-31

## Statement

Let $\sigma(n)$ be the sum of the positive divisors of $n$,
$\varphi(n)$ the totient function, and $\omega(n)$ the number of
distinct prime factors of $n$.

**Theorem.** Let $n$ be squarefree with $\omega(n)=5$.

- If $\sigma(n)=2\varphi(n)$, then $n$ is one of the $40$ values in
  Table 1, and every value in Table 1 satisfies the equation.
- If $\sigma(n)=3\varphi(n)$, then $n$ is one of the $27$ values in
  Table 2, and every value in Table 2 satisfies the equation.

This is an explicit finite classification. The method is elementary
backtracking; no claim of depth is made. The framing literature
classifies $\sigma(n)=a\varphi(n)$ for $\omega(n)\le 3$ in general
and gives finiteness and upper bounds at fixed $\omega(n)$ [1, 2];
the lists below are the $\omega(n)=5$ squarefree cases for $a=2,3$.

## Reduction

Write $n=p_1p_2p_3p_4p_5$ with $p_1<p_2<p_3<p_4<p_5$ prime. Since
$n$ is squarefree,
$$
\frac{\sigma(n)}{\varphi(n)}
=\prod_{i=1}^{5}\frac{p_i+1}{p_i-1}.
$$
Put $f(p)=(p+1)/(p-1)$ for prime $p$. Then $f$ is strictly
decreasing, $f(p)>1$, and the equation is
$$
f(p_1)f(p_2)f(p_3)f(p_4)f(p_5)=a,\qquad a\in\{2,3\}. \tag{1}
$$

## The two bounds

Suppose a prefix $p_1<\dots<p_j$ is fixed and the remaining
$r=5-j\ge2$ factors must multiply to a rational $R>1$, with next
prime $q$. Then:

1. $f(q)<R$, because the other $r-1$ factors exceed $1$.
   Equivalently $q>(R+1)/(R-1)$.
2. The product of $f$ over the $r$ consecutive primes starting at
   $q$ is at least $R$, because any other choice of $r$ distinct
   primes above the prefix, with smallest element at least $q$,
   gives a product no larger than this one, by monotonicity of
   $f$. The left side is decreasing in $q$, so admissible $q$
   form a finite initial segment of the primes above the bound in
   (1).

Both tests are exact rational inequalities. When $r=1$, the last
prime is forced: $f(p_5)=R$ gives
$$
p_5=\frac{R+1}{R-1}, \tag{2}
$$
so $R>1$, the right side of (2) must be an integer, that integer
must be prime, and it must exceed $p_4$. Primality of the forced
value is checked by deterministic trial division; it is never
checked by membership in a finite prime table, which would
silently cap the search.

It remains to run the finite tree. The first steps are short
enough to do by hand and are recorded here as a check on the
certificate.

### The case $a=2$

$p_1=2$ gives $f(p_1)=3>2$, and $p_1=3$ gives $f(p_1)=2$ with the
remaining factors exceeding $1$, so $p_1\ge5$. If $p_1\ge11$ then
the left side of (1) is at most
$f(11)f(13)f(17)f(19)f(23)=21/11<2$. Hence $p_1\in\{5,7\}$.

If $p_1=5$, the remaining product is $R=4/3$; bound (1) gives
$p_2\ge11$, and $p_2\ge23$ would give a remaining product at most
$f(23)f(29)f(31)f(37)=304/231<4/3$, so
$p_2\in\{11,13,17,19\}$. If $p_1=7$, then $R=3/2$, bound (1) gives
$p_2\ge11$, and $p_2\ge17$ would give at most
$f(17)f(19)f(23)f(29)=225/154<3/2$, so $p_2\in\{11,13\}$. There
are $6$ possibilities for $(p_1,p_2)$.

Applying the two bounds twice more gives $24$ possibilities for
$(p_1,p_2,p_3)$ and $154$ candidate quadruples
$(p_1,p_2,p_3,p_4)$; the certificate enumerates them in exact
rational arithmetic and asserts these counts. For each quadruple,
(2) forces $p_5$; exactly $40$ quadruples give a prime
$p_5>p_4$. These are Table 1.

### The case $a=3$

$p_1=2$ gives $f(p_1)=3$ with the remaining factors exceeding
$1$, so $p_1\ge3$. If $p_1\ge7$ then the left side of (1) is at
most $f(7)f(11)f(13)f(17)f(19)=7/3<3$. Hence $p_1\in\{3,5\}$.

The same two bounds give $4$ possibilities for $(p_1,p_2)$,
$13$ for $(p_1,p_2,p_3)$, and $86$ candidate quadruples; exactly
$27$ give a prime $p_5>p_4$ by (2). These are Table 2.

As a consistency check, the solutions in Table 2 with $p_1=3$
and $p_2\ge11$ correspond to the solutions in Table 1 with
$p_1=7$: replacing $f(7)=4/3$ by $f(3)=2$ multiplies the total
product by $3/2$, taking $a=2$ to $a=3$, and there are $7$ of
each.

## Tables

Table 1: prime factorisations for $a=2$ ($40$ solutions), in
lexicographic order of $(p_1,\dots,p_5)$ reading down the
columns.

```
(5,11,23,113,3079)    (5,13,19,83,491)
(5,11,23,127,769)     (5,13,19,101,239)
(5,11,23,199,241)     (5,13,19,107,211)
(5,11,29,59,811)      (5,13,19,113,191)
(5,11,29,67,307)      (5,13,23,71,109)
(5,11,29,73,223)      (5,13,29,37,191)
(5,11,29,79,181)      (5,13,29,41,127)
(5,11,29,83,163)      (5,13,31,43,89)
(5,11,29,97,127)      (5,17,19,37,191)
(5,11,31,73,149)      (5,17,19,41,127)
(5,11,31,89,109)      (5,17,23,31,109)
(5,11,37,43,419)      (5,19,23,41,43)
(5,11,37,47,229)      (5,19,29,31,41)
(5,11,41,43,199)      (7,11,13,31,449)
(5,13,17,131,4159)    (7,11,13,43,89)
(5,13,17,139,1471)    (7,11,17,23,109)
(5,13,17,191,379)     (7,11,19,29,41)
(5,13,17,239,271)     (7,13,17,19,71)
(5,13,19,73,2591)     (7,13,17,23,43)
(5,13,19,79,701)      (7,13,17,29,31)
```

The smallest value is $n=1390753$ and the largest is
$n=602036045$; the largest prime occurring is $4159$.

Table 2: prime factorisations for $a=3$ ($27$ solutions), in
lexicographic order of $(p_1,\dots,p_5)$ reading down the
columns.

```
(3,7,19,163,13121)    (3,11,13,31,449)
(3,7,19,167,4481)     (3,11,13,43,89)
(3,7,19,179,1601)     (3,11,17,23,109)
(3,7,19,193,971)      (3,11,19,29,41)
(3,7,19,197,881)      (3,13,17,19,71)
(3,7,19,233,521)      (3,13,17,23,43)
(3,7,19,251,449)      (3,13,17,29,31)
(3,7,19,257,431)      (5,7,11,13,29)
(3,7,19,269,401)      (5,7,11,17,19)
(3,7,23,71,769)
(3,7,23,73,593)
(3,7,23,89,241)
(3,7,23,97,197)
(3,7,29,43,881)
(3,7,29,53,181)
(3,7,29,71,97)
(3,7,31,41,449)
(3,7,41,43,89)
```

The smallest value is $n=124355$ and the largest is
$n=853350477$; the largest prime occurring is $13121$.

Every entry in both tables satisfies $\prod(p_i+1)=a\prod(p_i-1)$
directly, which is $\sigma(n)=a\varphi(n)$ for squarefree $n$.
Completeness is the content of the two bounds and the finite
enumeration: any solution must pass through one of the enumerated
prefixes, and its fifth prime must be the forced value (2).

## Certificate

`certificate.py` performs the enumeration in exact rational
arithmetic (no floating point in any decision), asserts the node
counts $[1,2,6,24,154]$ for $a=2$ and $[1,2,4,13,86]$ for $a=3$
by prefix length, verifies every listed solution directly, and
repeats the whole enumeration using only the weaker bound
$f(q)^r>R$ in place of bound (2), obtaining identical lists. It
runs in well under a second.

## References

[1] Journal of Integer Sequences 16 (2013), Article 13.8.8
(first part of the two-part study of the ratio
$\sigma(n)/\varphi(n)$ cited in the text).

[2] Journal of Integer Sequences 17 (2014), Article 14.9.2
(second part of the same study).
