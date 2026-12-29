# OEIS A250030, Ianakiev's Conjecture 2 — paper proof draft

## Statement

For $m>1$ with prime factorisation $m=\prod p^{e_p}$, let
$$f(m)=\sum_p (p+e_p),$$
and put $f(1)=0$ as an auxiliary convention. For $n>5$ iterate $f$ until
reaching $5$ (termination is proved below), and let $S(n)$ be the sum of the
orbit terms excluding the final $5$; $S(5)=0$.

**Theorem.** For $n>5$, $n\nmid S(n)$, except for $n=8$ and $n=9$
(where $f(n)=5$ and $S(n)=n$).

Since $S(n)=n+S(f(n))$, it suffices to show $n\nmid S(f(n))$ for
$n\notin\{8,9\}$. Note $n=5$ is excluded from the domain: literally
$S(5)=0$ is divisible by $5$.

The proof is analytic for $n>2000$ and computational for $n\le 2000$
(script `verify.py`, output: "All checks passed for 6 <= n <= 2000.").

## 1. Elementary facts about $f$

If $m$ is composite and $m>9$ then $f(m)\ge 6$: with at least two distinct
prime factors the sum is at least $(2+1)+(3+1)=7$; for a prime power
$p^e$, $e\ge2$, $f(m)=p+e\ge5$ with equality only for $m=8,9$.
Also $f(m)=5$ with $m$ composite forces $m\in\{8,9\}$.

We use $\log_2 m\le\sqrt m$ for $m\ge16$ (since $2^s/s^2$ is increasing
for $s\ge4$ and equals $1$ at $s=4$, with $s=\sqrt m$), and
$e_p\le\log_2 m$ for each exponent.

**Lemma F.** Let $m$ be composite.

- (F1) $f(m)\le m/2+4$.
- (F2) If $m$ is not twice a prime, $f(m)\le m/3+5$.
- (F3) If $m>2000$, $4\mid m$ and $m$ is not $4$ times a prime,
  $f(m)\le m/6+20$.
- (F4) If $y>2000$ is odd composite and $f(y)$ is an odd prime,
  $f(y)\le y/9+9$.
- (F5) If $m>2000$ and the largest prime factor of $m$ occurs with
  exponent $\ge2$, $f(m)\le m/6+20$.

*Proof.* (F1), (F2) are checked computationally for $6\le m\le2000$,
and for $m=4$ directly ($f(4)=4\le6$); assume
$m>2000$ and (F1), (F2) for smaller composite arguments. Let $q$ be the
largest prime factor of $m$.

First (F5) for this $m$, using (F1) below $m$: write $m=q^e t$, $e\ge2$,
$q\nmid t$, so $f(m)=q+e+f(t)$, $q\le\sqrt m$, $e\le\log_2 m$,
$t\le m/q^2\le m/4$.
If $t=1$, $f(m)=q+e\le\sqrt m+\log_2 m\le2\sqrt m\le m/6+20$
($\sqrt m>44$). If $t$ is prime, $t\le q$ and
$f(m)\le2\sqrt m+\log_2 m+1\le3\sqrt m+1\le m/6+20$.
If $t$ is composite, $f(t)\le t/2+4$ by (F1). For $q=2$,
$f(m)\le2+e+m/8+4\le m/6+20$ since $\log_2 m\le\sqrt m\le m/24+14$.
For $q\ge3$, $t\le m/9$ and
$f(m)\le\sqrt m+\log_2 m+m/18+4\le m/6+20$. This is (F5).

Now (F1), (F2) for $m$. If $q$ has exponent $\ge2$, (F5) gives
$f(m)\le m/6+20\le m/3+5$ (as $m>2000$), proving both (such $m$ is not
twice a prime). Otherwise $m=qt$, $q\nmid t$, $t\ge2$, and
$f(m)=q+1+f(t)$.
- $t=2$: $m=2q$, $f(m)=q+4=m/2+4$, giving (F1); (F2) does not apply.
- $t=3$: $f(m)=q+5=m/3+5$.
- $t=4$: $f(m)=q+5=m/4+5\le m/3+5$.
- $t\ge5$ prime: $f(m)=q+t+2$ with $t<q$ (distinct primes, $t\le q$).
  For $t=5$, $q\ge7$ and $qt/3+5-(q+t+2)=2q/3-2>0$.
  For $t\ge7$, $q\ge11$ and
  $qt/3+5-(q+t+2)=q(t/3-1)-t+3\ge11(t/3-1)-t+3=8t/3-8>0$.
- $t\ge6$ composite: $f(t)\le t/2+4$ by (F1) below $m$, so
  $f(m)\le q+t/2+5$, and $q+t/2\le qt/3$ is equivalent to
  $1/t+1/(2q)\le1/3$. If $t=6$ then $q\nmid6$ and $q$ largest gives
  $q\ge5$, so $1/6+1/10<1/3$; if $t\ge8$ then $q\ge3$ and
  $1/8+1/6=7/24<1/3$.
Thus $f(m)\le m/3+5$ whenever $t\ge3$, proving (F2), and (F1) follows
since $m/3+5\le m/2+4$ for $m\ge6$. This completes the induction for
(F1), (F2), and (F5) holds for all $m>2000$ by the argument above.

(F3): $m>2000$, $4\mid m$, $m$ not $4$ times a prime. If the largest
prime factor has exponent $\ge2$, use (F5). Else $m=qt$ with $q$ odd
($q=2$ would make $m$ a power of $2$), $4\mid t$, $t\ne4$, so $t\ge8$
and $f(m)=q+1+f(t)\le q+t/2+5$ by (F1). Now
$m/6+20-(q+t/2+5)=qt/6-q-t/2+15$, which is $12$ for $q=3$ and at
least $q/3+11>0$ for $q\ge5$, $t\ge8$.

(F4): $y>2000$ odd composite, $f(y)$ an odd prime, $q$ the largest
prime factor. If $q$ has exponent $e\ge2$, write $y=q^e t$, $q\ge3$:
$t=1$ gives $f(y)=q+e\le2\sqrt y\le y/9+9$; $t$ prime gives
$f(y)\le2\sqrt y+\log_2 y+1\le3\sqrt y+1\le y/9+9$; $t$ composite
gives $t\le y/9$ and
$f(y)\le\sqrt y+\log_2 y+y/18+4\le2\sqrt y+y/18+4\le y/9+9$
(all using $\sqrt y>44$). If $q$ has exponent $1$, $y=qt$ with
$t\ne1$ ($y$ composite) and $t$ not prime (else
$f(y)=q+1+t+1$ is even), so $t$ is odd composite, $t\ge9$, and by (F2)
$f(y)=q+1+f(t)\le q+t/3+6$. Finally
$qt/9+9-(q+t/3+6)=(q-3)(t-9)/9\ge0$. ∎

## 2. Bounds on $S$ and termination

**Lemma S.** For all $m>5$ the $f$-orbit of $m$ reaches $5$, and

- (A) $S(m)\le4m+120$;
- (B) $m$ even: $S(m)\le5m/2+60$;
- (C) $m$ odd composite: $S(m)\le11m/6+80$;
- (E) $m$ even, $m/2$ composite: $S(m)\le2m+40$.

*Proof.* Computationally verified for $m\le2000$. Let $m>2000$ and
assume the lemma below $m$. Termination: if $m$ is composite,
$6\le f(m)\le m/2+4<m$ by §1 and (F1), so the orbit continues from a
smaller argument and $S(m)=m+S(f(m))$. If $m=p$ is prime, the orbit is
$p\to p+1\to f(p+1)$ with $6\le f(p+1)\le(p+1)/2+4<p$, so
$S(p)=2p+1+S(f(p+1))$. We prove (E), (B), (C), then (A) in that order; apart from (B)
using (E) at the same $m$ and (A) for composite $m$ using (B)/(C)
at the same $m$ (both already proved in this order), every use is
at a strictly smaller argument.

(E) $m=2t$, $t$ composite. If $t$ is odd composite,
$f(m)=3+f(t)\le t/3+8=m/6+8$ by (F2), so by (A) below $m$,
$S(m)\le m+4(m/6+8)+120=5m/3+152\le2m+40$ ($m>2000$).
If $t$ is even, $4\mid m$. If $m=4q$, $q$ prime, then
$f(m)=q+5$ is even and $<m$, so by (B) below $m$,
$S(m)=4q+S(q+5)\le4q+5(q+5)/2+60=13q/2+72.5\le8q+40=2m+40$
($q>500$). Otherwise (F3) gives $f(m)\le m/6+20$ and (A) below $m$
gives $S(m)\le m+4(m/6+20)+120=5m/3+200\le2m+40$.

(B) $m$ even. If $m/2$ is composite, (E) gives
$S(m)\le2m+40\le5m/2+60$. Else $m=2q$, $q$ prime, $q>1000$, and
$S(m)=2q+S(q+4)$ with $q+4$ odd, $q+4<m$.
If $q+4$ is composite, (C) below $m$ gives
$S(m)\le2q+11(q+4)/6+80=23q/6+87.4\le5q+60$ ($q>1000$).
If $r=q+4$ is prime, then $r>3$ forces $q\equiv1\pmod3$
($q\equiv2\pmod3$ would make $3\mid r$), so $q+5$ is divisible by
$6$ and $(q+5)/2$ is divisible by $3$ and $>3$, hence composite.
Thus (E) below $m$ applies to $q+5$ and
$S(m)=2q+r+S(q+5)\le2q+(q+4)+2(q+5)+40=5q+54\le5m/2+60$.

(C) $y$ odd composite, $x=f(y)\le y/3+5$ by (F2), $6\le x<y$,
$S(y)=y+S(x)$.
If $x$ is even, (B) gives $S(y)\le y+5x/2+60\le11y/6+72.5$.
If $x$ is odd composite, (C) below $y$ gives
$S(y)\le y+11x/6+80\le29y/18+89.2\le11y/6+80$ ($y>2000$).
If $x$ is an odd prime, (F4) gives $x\le y/9+9$ and (A) below $y$
gives $S(y)\le y+4x+120\le13y/9+156\le11y/6+80$ ($y>2000$).

(A) Composite $m$ follows from (B)/(C). Let $m=p$ prime,
$x=f(p+1)$, $S(p)=2p+1+S(x)$, $x<p$.
If $p+1$ is not twice a prime, $x\le(p+1)/3+5$ by (F2) and (A) below
$p$ gives $S(p)\le2p+1+4x+120\le10p/3+142.4\le4p+120$.
If $p+1=2q$, $q$ prime, $x=q+4$ odd. If $x$ is composite, (C) gives
$S(p)\le2p+1+11(q+4)/6+80=35p/12+89.3\le4p+120$ (using
$q=(p+1)/2$). If $x=r$ is prime, as in (B) the number $q+5$ is even
with composite half, so (E) gives
$S(p)=2p+1+r+S(q+5)\le2p+1+(q+4)+2(q+5)+40=7p/2+56.5\le4p+120$. ∎

In particular $S(z)\ge z$ for $z>5$ (the orbit sum includes $z$).

## 3. Proof of the theorem for $n>2000$

Let $T=S(f(n))>0$; we show $n\nmid T$. Two auxiliary estimates:
if $qt>2000$, $t\ge8$, $q\ge7$ then $qt-4q-2t>142$
(for $t\ge36$: $q(t-4)-2t\ge7(t-4)-2t=5t-28\ge152$;
for $8\le t\le35$: $q>2000/35>57$, so $q(t-4)-2t\ge59\cdot4-70=166$);
and if all prime factors of $N>2000$ are $\le5$ then
$f(N)\le10+3\log_2 N$, so $S(f(N))\le160+12\sqrt N<N-2$
(since $\sqrt N>44$, $N-2-160-12\sqrt N
=\sqrt N(\sqrt N-12)-162>44\cdot32-162>0$).

**Case 1: $n=p$ prime.** $T=S(p+1)>p+1>p$.

*1a. $p+1=2q$, $q$ prime $>1000$.* $T=2q+S(q+4)$, $p=2q-1$.
If $r=q+4$ is prime, $2q+9\le S(r)\le3q+54$ (lower bound:
$S(r)\ge r+(r+1)$; upper bound as in (B) via (E) on $q+5$), so
$4q+9\le T\le5q+54$, strictly between $2p=4q-2$ and $3p=6q-3$
($q>57$). If $q+4$ is composite, (C) gives
$T\le2q+11(q+4)/6+80=23q/6+87.4<4q-2=2p$ ($q>536$), and $T>p$.

*1b. $p+1$ not twice a prime.* Write $T=p+1+S(x)$, $x=f(p+1)$; we
show $S(x)<p-1$, hence $p<T<2p$. Let $q$ be the largest prime
factor of $p+1$.
If $q$ has exponent $\ge2$, (F5) and (A) give
$S(x)\le4x+120\le2(p+1)/3+200<p-1$ ($p>2000$).
Else $p+1=qt$, $q\nmid t$, $t$ even (as $p+1$ is even and $q$ odd;
$q=2$ would be the exponent case), $t\ge4$ ($t=2$ is case 1a),
$x=q+1+f(t)$.
$t=4$: $x=q+5$ even, $S(x)\le5x/2+60=5q/2+72.5<4q-2=p-1$.
$t=6$: $S(x)\le4(q+8)+120=4q+152<6q-2=p-1$ ($q>333$).
$t\ge8$: $t$ composite, $x\le q+t/2+5$ by (F1),
$S(x)\le4q+2t+140$. If $q\ge7$ this is $<qt-2=p-1$ by the auxiliary
estimate. If $q\le5$, all prime factors of $p+1$ are $\le5$ and the
second auxiliary estimate gives $S(x)<p-1$.

**Case 2: $n=2q$, $q$ prime $>1000$.** $T=S(q+4)$.
If $q+4$ is prime, $2q+9\le T\le3q+54$ as in 1a, so
$n=2q<T<4q=2n$. If $q+4$ is composite, (C) gives
$T\le11(q+4)/6+80<2q=n$ ($q>536$), and $T>0$.

**Case 3: $n$ composite, not twice a prime.** We show $T<n$.
Let $q$ be the largest prime factor of $n$, $x=f(n)$.
If $q$ has exponent $\ge2$, (F5) and (A) give
$T\le4x+120\le2n/3+200<n$.
Else $n=qt$, $q\nmid t$, $t\ge3$ ($t=2$ is Case 2), $x=q+1+f(t)$.
$t=3$: $x=q+5$ even ($q>666$), $T\le5x/2+60=5q/2+72.5<3q=n$.
$t=4$: $x=q+5$ even, $T\le5q/2+72.5<4q=n$.
$t=5$: $x=q+7$ even ($q>400$), $T\le5q/2+77.5<5q=n$.
$t=6$: $T\le4(q+8)+120=4q+152<6q=n$ ($q>333$).
$t\ge7$ prime: $t<q$, both odd, $x=q+t+2$ even,
$T\le5x/2+60$. For $t=7$, $q>285$ and $T\le5q/2+82.5<7q=n$.
For $t\ge11$, $q\ge t+2$ and
$qt-(5(q+t+2)/2+60)=q(t-5/2)-5t/2-65
\ge(t+2)(t-5/2)-5t/2-65=t^2-3t-70>0$.
$t\ge8$ composite: $x\le q+t/2+5$, $T\le4q+2t+140$; if $q\ge7$
this is $<qt=n$ by the auxiliary estimate, and if $q\le5$ all
prime factors of $n$ are $\le5$ and $T\le160+12\sqrt n<n$.

In all cases $T$ is positive and not a multiple of $n$. Together
with the computational check for $6\le n\le2000$, this proves the
theorem. ∎

## 4. Remarks

- This is a small result: an obscure OEIS conjecture, settled by
  elementary bounds plus a finite check to $2000$.
- Termination (Conjecture 1) is reproved as part of Lemma S; the
  2015 OEIS proof outline is not needed.
- Novelty status and the final novelty re-check are recorded
  separately; "solved" should only be claimed after adversarial
  verification of this draft and that re-check.
