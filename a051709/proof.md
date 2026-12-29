# A051709: Finiteness and bound for solutions to $\sigma(n)+\varphi(n)-2n=k$ ($k\ge 3$)

Put $f(n)=\sigma(n)+\varphi(n)-2n$. Let $\omega(n)$ be the number of distinct
prime factors of $n$.

## Theorem

For each fixed integer $k\ge 3$, there are only finitely many positive integers $n$ with $f(n)=k$;
in fact, every solution satisfies

$$n\le (k-1)^3$$

Equality holds only when $n=p^3$ ($p$ prime, in which case $k=p+1$).

## Preliminaries

**Prime powers.** For $a\ge 1$, $\sigma(p^a)=1+p+\cdots+p^a$ and
$\varphi(p^a)=p^a-p^{a-1}$, so

$$f(p^a)=1+p+\cdots+p^{a-2},$$

where this is the empty sum $0$ for $a=1$ and $1$ for $a=2$. In particular, $f(p^a)\ge 0$.
Also, putting $u(m)=\sigma(m)-m$ and $v(m)=m-\varphi(m)$, we have $f(m)=u(m)-v(m)$ and

$$u(p^a)=1+p+\cdots+p^{a-1},\qquad v(p^a)=p^{a-1}.$$

**Multiplicative decomposition.** If $\gcd(m,t)=1$, multiplicativity of $\sigma,\varphi$ gives
$\sigma(mt)=(m+u(m))(t+u(t))$ and $\varphi(mt)=(m-v(m))(t-v(t))$, so
expanding gives

$$f(mt)=t\,f(m)+m\,f(t)+u(m)u(t)+v(m)v(t). \tag{*}$$

For $n=1$, $f(n)=0$, so $n=1$ is not a solution with $k\ge 3$; it therefore suffices to consider
the case $\omega(n)\ge 1$.

## Case 1: $\omega(n)=1$, i.e. $n=p^a$

Since $f(p)=0$ and $f(p^2)=1$, if $k=f(n)\ge 3$ then $a\ge 3$. In this case

$$k-1=p+p^2+\cdots+p^{a-2}\ge p^{a-2},$$

so $(k-1)^3\ge p^{3a-6}\ge p^a=n$ (for $a\ge 3$, $3a-6\ge a$).
For $a=3$, $k-1=p$ and $n=p^3$, so equality holds; for $a>3$,
$k-1>p^{a-2}$ and $3a-6>a$, so the inequality is strict.

## Case 2: $\omega(n)=2$, i.e. $n=p^a q^b$ ($p\ne q$ primes, $a,b\ge 1$)

If $a=b=1$, then by $(*)$, $f(p)=f(q)=0$ and $u=v=1$, so $f(n)=2$, contradicting
$k\ge 3$. Hence one of the exponents is at least $2$, and swapping names we may
assume $a\ge 2$.

Apply $(*)$ with $m=p^a$, $t=q^b$:

$$f(n)=q^b f(p^a)+p^a f(q^b)+u(p^a)u(q^b)+v(p^a)v(q^b).$$

Bound each term from below. Put $A=p^{a-2}q^b$, $B=p^{a-1}q^{b-1}$. Then

- $f(p^a)=1+\cdots+p^{a-2}\ge p^{a-2}$, so $q^b f(p^a)\ge A$;
- $f(q^b)\ge 0$, so $p^a f(q^b)\ge 0$;
- $v(p^a)v(q^b)=p^{a-1}q^{b-1}=B$;
- since $a\ge 2$, $u(p^a)=1+\cdots+p^{a-1}\ge p^{a-1}+1$, and
  $u(q^b)=1+\cdots+q^{b-1}\ge q^{b-1}$, so
  $u(p^a)u(q^b)\ge B+q^{b-1}\ge B+1$.

Hence $f(n)\ge A+2B+1$, and by AM–GM,

$$k-1=f(n)-1\ge A+B+B\ge 3(AB^2)^{1/3}.$$

But $AB^2=p^{3a-4}q^{3b-2}$, and for $a\ge 2$, $b\ge 1$,
$3a-4\ge a$ and $3b-2\ge b$, so $AB^2\ge p^aq^b=n$. Thus in this case we get the
stronger bound

$$k-1\ge 3n^{1/3},\qquad n\le\left(\frac{k-1}{3}\right)^3<(k-1)^3.$$

## Case 3: $\omega(n)\ge 3$

We have $\sigma(n)/n=\prod_{p^a\Vert n}(1+1/p+\cdots+1/p^a)
\ge\prod_{p\mid n}(1+1/p)$ and
$\varphi(n)/n=\prod_{p\mid n}(1-1/p)$.
If $e_j$ are the elementary symmetric sums of the $x_p=1/p$, then
$\prod(1+x_p)+\prod(1-x_p)=2(1+e_2+e_4+\cdots)\ge 2+2e_2$, so

$$f(n)\ge 2n e_2=2\sum_{p<q,\ p,q\mid n}\frac{n}{pq}.$$

Choosing three distinct prime factors $p,q,r$, the sum on the right is at least the
three terms among them, so by AM–GM,

$$f(n)\ge 2\left(\frac{n}{pq}+\frac{n}{pr}+\frac{n}{qr}\right)
\ge 6\left(\frac{n^3}{(pqr)^2}\right)^{1/3}.$$

Since $pqr\mid n$, writing $n=pqr\cdot s$ ($s\ge 1$ an integer) gives
$n^3/(pqr)^2=ns^2\ge n$. Hence $f(n)\ge 6n^{1/3}$ and
$k-1=f(n)-1\ge 6n^{1/3}-1>n^{1/3}$, i.e. $n<(k-1)^3$.

## Conclusion

In all cases $n\le(k-1)^3$, so for fixed $k\ge 3$ there are only finitely many
solutions. Equality holds only for $a=3$ in Case 1, i.e. $n=p^3$ ($k=p+1$). $\square$

Remark: $k=0,1,2$ each contain infinite families (primes, prime squares, products of
two distinct primes, respectively), so the condition $k\ge 3$ is exactly the threshold.
Novelty is at the level of "no proof found" within the scope of the check in the candidate
survey file (section D3 of `next-candidates-20261229d.md`), and we claim no priority.

## Numerical verification

Exhaustive check for $n\le 2{,}000{,}000$ using `verify.py` (a linear sieve computing
$\varphi,\sigma,\omega$ and squarefreeness, using integer arithmetic only; the sieve itself
was checked against direct computation of divisor sums and counts of coprime residues for
$n\le 500$):

- 0 violations: $f(n)\ge 3\Rightarrow n\le(f(n)-1)^3$;
  if $\omega=2$ and $n$ has a squared factor, $(f(n)-1)^3\ge 27n$;
  if $\omega\ge 3$, $f(n)^3\ge 216n$;
  if $\omega=2$ and $n$ is squarefree, $f(n)=2$.
- $\max n/(f(n)-1)^3=1.0$ ($f(n)\ge 3$), and the equality cases agree exactly with the
  30 prime cubes $p^3\le 2{,}000{,}000$.
- Thanks to the bound, the list of solutions below for $3\le k\le 30$ is complete
  (it suffices to take $n\le 29^3=24{,}389$):

| $k$ | solutions $n$ |
|---|---|
| 3 | 8 |
| 4 | 27 |
| 5 | (none) |
| 6 | 125 |
| 7 | 16 |
| 8 | 12, 343 |
| 9 | 18 |
| 10 | 20 |
| 11 | (none) |
| 12 | 28, 45, 1331 |
| 13 | 50, 81 |
| 14 | 63, 75, 2197 |
| 15 | 32 |
| 16 | 44 |
| 17 | 98 |
| 18 | 52, 99, 147, 175, 4913 |
| 19 | (none) |
| 20 | 24, 30, 117, 245, 6859 |
| 21 | (none) |
| 22 | 68, 275 |
| 23 | (none) |
| 24 | 42, 76, 153, 325, 12167 |
| 25 | 242 |
| 26 | 40, 171, 363, 539 |
| 27 | (none) |
| 28 | 70, 92, 425, 605, 637 |
| 29 | 338 |
| 30 | 54, 105, 207, 475, 507, 847, 24389 |
