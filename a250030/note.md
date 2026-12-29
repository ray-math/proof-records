# OEIS A250030, Ianakiev's Conjecture 2

2026-12-29. This is a paper proof, with the finite range checked by `certificate.py`.

## Statement

When the prime factorization of $m>1$ is $\prod p^e$, put

$$f(m)=\sum_{p^e\parallel m}(p+e)$$

(OEIS A008474). We show below that iterating $f$ from $n>5$ reaches 5;
let $S(n)$ be the sum of the orbit up to before reaching 5 (excluding 5), and put $S(5)=0$.

**Theorem.** If $n>5$ and $n\notin\{8,9\}$, then $n\nmid S(n)$.
For $n=8,9$, $f(n)=5$, so $S(n)=n$.

Note: for $n=5$, $S(5)=0$, so the literal statement is false; hence the domain is stated
explicitly as $n>5$. Conjecture 2 of OEIS A250030 (Ianakiev, 2015-05-06) is
recorded as verified up to $n\le 10^6$.

Since $S(n)=n+S(f(n))$, putting $T(n)=S(f(n))$, the problem becomes
showing that $n\nmid T(n)$ when $n\notin\{8,9\}$.

## Lemma 1 (bounds for f)

If $m$ is composite, the following hold.

- (a) $f(m)\le m/2+4$.
- (b) If $m\ne 2q$ ($q$ prime), then $f(m)\le m/3+5$.
- (c) If $m\ne 2q$ and $m\ne 3q$ ($q$ prime), then $f(m)\le m/4+7$.

Proof. Let $p$ be the smallest prime factor of $m$, and write $m=pt$.
If $p\mid t$ then $f(m)=f(t)+1$, and if $p\nmid t$ then $f(m)=p+1+f(t)$, so
in either case $f(m)\le p+1+f(t)$. So that (a) can be applied to $t$ when $t$ is composite,
(a) is proved by strong induction on $m$.

(a) Case $p=2$: if $t$ is an odd prime, $f(m)=t+4=m/2+4$;
if $t=2$, then $m=4$ and $f(4)=4\le 6$. If $t$ is an even
composite, $f(m)=f(t)+1\le t/2+5=m/4+5\le m/2+4$. If $t$ is an odd
composite, then $t\ge 9$ and $f(m)=3+f(t)\le m/4+7\le m/2+4$ ($m\ge 18$).

Case $p\ge 3$: if $t=q$ is prime, then $f(m)\le p+q+2$
(if $q=p$, $f(p^2)=p+2$, so the inequality holds), and since
$pq-2p-2q+4=(p-2)(q-2)\ge 1$, $f(m)\le pq/2+4=m/2+4$.
If $t$ is composite, all prime factors of $t$ are at least $p$, so $t\ge p^2$ and
$f(m)\le p+1+t/2+4$. The desired bound follows if $2p+2+t\le pt$, and indeed
$t(p-1)-2p-2\ge p^2(p-1)-2p-2>0$ ($p\ge 3$).

(b) If $p=2$, since $m\ne 2q$, $t$ is composite. If $t$ is even,
$f(m)\le m/4+5$; if $t$ is an odd composite, $f(m)\le m/4+7$, and
for $m\ge 24$, $m/4+7\le m/3+5$, leaving only the case $t=9$, $m=18$,
$f(18)=8\le 11$.

If $p=3$: when $t=q$ is prime, if $q=3$ then $f(9)=5\le 8$, and otherwise
$f(m)=q+5=m/3+5$. If $t$ is composite, then $m\ge 27$ and
$f(m)\le 4+f(t)\le m/6+8\le m/3+5$ ($m\ge 18$).

If $p\ge 5$: when $t=q$ is prime, $(p-3)(q-3)\ge 4$ gives
$pq\ge 3p+3q-5$, so $f(m)\le p+q+2\le pq/3+5$. If $t$ is composite,
$f(m)\le p+1+t/2+4$ and
$(pt/3+5)-(p+1+t/2+4)=t(2p-3)/6-p>0$
(substituting $t\ge p^2$, this is positive at $p=5$ and increasing in $p$).

(c) If $p=2$, the proof of (b) already gave $f(m)\le m/4+7$.
If $p=3$, then $t$ is not prime ($m=3q$ is excluded), so $t$ is composite and
$f(m)\le m/6+8\le m/4+7$ ($m\ge 27$).

If $p\ge 5$: when $t=q$ is prime, $(p-4)(q-4)\ge 1$ gives
$pq/4+7\ge p+q+3.25\ge f(m)$ ($f(m)\le p+q+2$). If $t$ is composite,
$(pt/4+7)-(p+1+t/2+4)=(p-2)(t/4-1)\ge 0$ ($t\ge p^2\ge 25$). ∎

## Termination and basic properties

If $m>5$ then $f(m)\ge 5$, and $f(m)=5$ only for $m=8,9$.
Indeed, if there is only one prime factor, then $m=p^e>5$ and $f(m)=p+e$, and
$p+e\le 5$ only for $(p,e)=(2,3),(3,2)$. If there are two or more prime factors,
$f(m)\ge (2+1)+(3+1)=7$.

The orbit reaches 5. The cases $m\le 9$ are checked directly:
$6\to7\to8\to5$, $7\to8\to5$, $8\to5$, $9\to5$.
If $m>9$ is composite, Lemma 1(a) gives $f(m)\le m/2+4<m$ and $f(m)\ge5$, so
by strong induction the orbit of $f(m)$ reaches 5. If $m=p>9$ is prime,
$f(p)=p+1$ and $f(p+1)\le(p+1)/2+4<p$, so apply induction to the orbit
$p\to p+1\to f(p+1)$.

Hence $S(m)=m+S(f(m))$ ($m>5$) is well defined, $S(m)\ge m$, and
if $p>5$ is prime, the orbit contains both $p$ and $p+1$, so $S(p)\ge 2p+1$.

## Lemma 2 (mod 3)

For a prime $q>3$, if $r=q+4$ is prime then $q\equiv1\pmod 6$ and
$q+5$ is divisible by 6. In particular, $q+5$ is not of the form $2\times$prime.

Proof. If $q\equiv2\pmod3$, then $r=q+4$ is divisible by 3 and $r>3$, a contradiction.
Since $q$ is not divisible by 3, $q\equiv1\pmod3$, and since $q$ is odd,
$q\equiv1\pmod6$. Hence $q+5\equiv0\pmod6$ and
$(q+5)/2$ is a multiple of 3. ∎

## Lemma 3 (bounds for S)

For $m>5$, the following hold.

- If $m$ is prime, $S(m)\le \tfrac72 m+130$.
- If $m=2q$ ($q$ prime), $S(m)\le \tfrac52 m+120$.
- For other composite $m$, $S(m)\le 2m+100$.

In particular, $S(m)\le \tfrac72 m+130$ for all $m>5$.

Proof. The cases $m\le 1000$ are checked by `certificate.py`.
For $m>1000$ we use strong induction. Below, the $S$ bounds are applied via the induction
hypothesis only to arguments smaller than $m$ (in the prime case, the bound for $p+1$ is
derived directly from the induction hypothesis for smaller arguments).

Case: $m$ is another composite. If $m=3q$ ($q$ prime), then $f(m)=q+5$, and
$q+5$ is an even composite, so by the induction hypothesis $S(q+5)\le\tfrac52(q+5)+120$.
Hence $S(m)=3q+S(q+5)\le\tfrac{11}{2}q+132.5\le 6q+100=2m+100$
($q>333$). If $m\ne3q$, Lemma 1(c) gives $f(m)\le m/4+7$, and
$S(m)\le m+\tfrac72(m/4+7)+130=\tfrac{15}{8}m+154.5\le2m+100$
($m>1000$).

Case: $m=2q$ ($q$ prime, $q>500$). $S(m)=2q+S(q+4)$.
If $q+4$ is composite, it is an odd other composite, so
$S(m)\le2q+2(q+4)+100=4q+108\le5q+120$.
If $r=q+4$ is prime, by Lemma 2, $q+5$ is another composite, and
$S(m)=2q+r+S(r+1)=3q+4+S(q+5)\le3q+4+2(q+5)+100=5q+114\le5q+120$.

Case: $m=p$ is prime. If $p+1=2q$, applying the argument for the $2q$ case above
via the induction hypothesis for the arguments $q+4,q+5<p$ gives
$S(p+1)\le5q+120$, and
$S(p)=p+S(p+1)\le p+5q+120=\tfrac72p+122.5\le\tfrac72p+130$.
If $p+1=c$ is another composite, then $c$ is even, so $c\ne3q$ ($q$ an odd prime), and
by Lemma 1(c), $f(c)\le c/4+7$, so
$S(p)=p+c+S(f(c))\le p+c+\tfrac72(c/4+7)+130
=\tfrac{23}{8}p+156.375\le\tfrac72p+130$ ($p>1000$). ∎

## Lemma 4

If $q>700$ is prime, then $S(q+5)<3q-10$.

Proof. $q+5$ is an even composite. If $q+5=2s$ ($s$ prime), then
$S(q+5)=q+5+S(s+4)\le q+5+\tfrac72(s+4)+130
=\tfrac{11}{4}q+157.75<3q-10$ ($q>671$).
If it is another composite, $S(q+5)\le2(q+5)+100=2q+110<3q-10$. ∎

## Lemma 5

If $c>2500$ is an odd composite, then $S(c)\notin\{2c-8,\,2c-10\}$.

Proof. Suppose $S(c)=2c-8$ or $2c-10$; then
$S(f(c))=c-8$ or $c-10$.

If $c\ne3t$ ($t$ prime), Lemma 1(c) gives $f(c)\le c/4+7$ and
$S(f(c))\le\tfrac72(c/4+7)+130=\tfrac78c+154.5<c-10$ ($c>1316$), a contradiction.

If $c=3t$ ($t$ prime), then $t>833$ and $f(c)=t+5$, so
$S(t+5)=3t-8$ or $3t-10$, but Lemma 4 gives $S(t+5)<3t-10$, a contradiction. ∎

## Proof of the theorem

The cases $n\le5000$ are checked by `certificate.py`. Let $n>5000$ and
put $T=T(n)=S(f(n))$. Then $n\mid S(n)$ is equivalent to $n\mid T$.

**Case: $n=p$ is prime.** $T=S(p+1)$, and $p+1$ is composite.
If $p+1=2q$, then $T\le\tfrac52(p+1)+120<3p$; if it is another composite,
$T\le2(p+1)+100<3p$. Also $T\ge p+1>p$. Hence if $p\mid T$, then
$T=2p$.

If $p+1=2q$, then $S(2q)=2q+S(q+4)=2p=4q-2$, so $S(q+4)=2q-2$.
If $q+4$ is prime, $S(q+4)\ge2(q+4)+1=2q+9$, a contradiction; if
$q+4=c$ is composite, then $c>2504$ is an odd composite and $S(c)=2c-10$,
contradicting Lemma 5.

If $p+1=c$ is another composite, then $S(c)=2p=2c-2$, so $S(f(c))=c-2$.
Since $c$ is even, $c\ne2q$ and $c\ne3q$, and by Lemma 1(c), $f(c)\le c/4+7$, so
$S(f(c))\le\tfrac78c+154.5<c-2$ ($c>1252$), a contradiction.

**Case: $n=2q$ ($q$ prime).** $q>2500$ and
$T=S(q+4)\le\tfrac72(q+4)+130<4q$, with $T\ge q+4>0$.
Hence if $2q\mid T$, then $T=2q$. If $q+4$ is prime,
$S(q+4)\ge2q+9$, a contradiction; if $q+4=c$ is composite,
$S(c)=2q=2c-8$, contradicting Lemma 5.

**Case: $n$ is another composite.** By Lemma 1(b), $f(n)\le n/3+5$, so
$T\le\tfrac72(n/3+5)+130=\tfrac76n+147.5<2n$. Also $f(n)\ne5$
($n\notin\{8,9\}$), so $T=S(f(n))\ge f(n)>0$.
Hence if $n\mid T$, then $T=n$.

If $n\ne3q$, Lemma 1(c) gives $f(n)\le n/4+7$ and
$T\le\tfrac78n+154.5<n$ ($n>1236$), a contradiction.
If $n=3q$ ($q$ prime), then $q>1666$ and $f(n)=q+5$, so
by Lemma 4, $T=S(q+5)<3q-10<n$, a contradiction.

In all cases $n\nmid T$, so $n\nmid S(n)$. ∎

## Assessment

This is a small result. It closes one OEIS conjecture that nobody cares about, and
the method is bounding lemmas, case analysis, and a finite-range computational check.
No Lean formalization was done.
