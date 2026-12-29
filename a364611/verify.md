# A364611 D(p) boundary formulas: adversarial verification of the proof

Subject: `proof.md` (prime $p\ge5$, $a_p(p^m-1)=2^{(p-1)m-1}$,
$a_p(p^m-2)=3^{m-1}2^{(p-2)m-1}$). Novelty and permutativity are out of scope.

## Conclusion

**There are no logical gaps.** Instantiating the key lemmas (the invariants, the enumeration of candidates, the induction order for $L_m$,
and the equality cases) at representative values and rechecking them with an independent simulation showed that
the assumptions genuinely hold and the conclusion implies the needed bound (that the candidate has not appeared earlier).
However, the representative values $p=5,m=2$ and $p=7,m=3$ alone do not instantiate the branch $j\le m-3$ or the exclusion for $i>j$
(see below), so an example with $p=5,m=4$ was checked additionally.
There is one suggestion for improving the exposition (making the use of $P(m-1)$ in §5 explicit), but it is not an error in the proof.

## 1. Check of Lemma 1 and the Corollary

- Distinctness: for $k>0$ this holds by construction, and for $k=0$ ($n=p^e$),
  $a(t)=p^e\Rightarrow v_p(t)=e\Rightarrow t\ge p^e=n$, contradicting $t<n$. No circularity
  (the invariants depend only on indices with $k<n$).
- (i) $v_p(k)=v_p(n)$: both the case $v_p(k)<e$ and the case $k=tp^e$ ($1\le t\le p-2$) are correct. (ii) $s_p(n)=s_p(k)+1$: since $d\le p-2$ there is no carry. Correct.
- Corollary: $V=2^A3^B$, and since $p\ge5$, $v_p(V)=0$, so $s_p(s)=A+B+1$.
  At the actual points of use, $A,B\ge0$, and where divisibility by $3$ is used
  ($L_m$, $Y_m$), it was confirmed that $B\ge1$
  ($L_m$: $B=m-1-j\ge1$; $Y_m$: $B=m-1\ge1$).
- Choice of $q$: if $q=2$ has not appeared, then since $2$ is the smallest prime ($2\ne p$), $q=2$;
  if doubling is blocked and tripling has not appeared, then since there is no prime in between and $3\ne p$, $q=3$.
  The assumption $p\ge5$ is used exactly here (excluding $p=3$ is justified).

## 2. Check of Lemma 2 (enumeration of candidates, equality cases)

If $s=dp^{m-1}+r$ with $s<cp^{m-1}$, then $d\le c-1$ and
$(c-1-d)+[(m-1)(p-1)-s_p(r)]$ is a sum of two nonnegative integers,
equal to $0$ in the first digit-sum case and to $1$ in the second.
Equality conditions: $s_p(r)$ maximal $\iff r=p^{m-1}-1$;
one less than maximal $\iff$ exactly one digit is $p-2$ and the rest are $p-1$
$\iff r=p^{m-1}-1-p^i$ ($0\le i\le m-2$). The enumeration is complete and non-overlapping.
The case $c=p$ (allowing $d=p-1$) is also fine.
In the simulation below, for $p=5$ ($m=2,3,4$) and $p=7$ ($m=2,3$), it was verified exhaustively for all
$2\le c\le p$ that the set of candidates exactly matches the predicted set.

Recomputing whether the candidate digit sum at each step exactly equals the threshold value in Lemma 2:

- $X_m$: $A+B+1=(p-1)(m-1)+c-1=(c-1)+(m-1)(p-1)$ → the only candidate is $s=x_c$.
  This contradicts $s<x_c$, so the doubled candidate has not appeared. The strongest form of exclusion.
- $L_m$ ($c=2$): $s_p=(p-1)(m-1)$ → candidates $p^{m-1}-1$ or
  $2p^{m-1}-1-p^i$. $i=0$ is larger than $\ell_{2,j}$ ($p^j>1$),
  $i<j$ is larger, $i=j$ is the index itself, and for $i>j$ the exponent of $3$ is smaller, so the value differs.
- $L_m$ ($c\ge3$), $Y_m$ ($c\ge3$): $s_p=(p-1)(m-1)+c-2$ → candidates
  $x_{c-1}$ (a power of $2$, while the target value is a multiple of $3$) or
  $cp^{m-1}-1-p^i$ ($i=0$ is at least the target index, and for $i\ge1$ this is $\ell_{c,i}$,
  with a smaller exponent of $3$).
- $Y_m$ ($c=2$): $s_p=(p-1)(m-1)$, the same candidate analysis as for $L_m$ with $c=2$.
  If $m=2$, there is no candidate with $i\ge1$ at all ($i\le m-2=0$) — the treatment in the text is correct.

That differing exponents of $3$ imply differing values is justified by unique factorization.

## 3. Check of the induction order (dependencies)

The dependency relation was confirmed to be acyclic.

- $X_m(c)\leftarrow X_m(c-1)$ ($c$ increasing). No dependence on $L_m$ or $Y_m$.
- $L_m(j,2)\leftarrow X_{m-1}$ ($j=m-2$) or the case $c=p$ of $L_{m-1}$
  ($j\le m-3$, where $m\ge4$, so $L_{m-1}$ is included in $P(m-1)$);
  to block $2a(u)$, $a(p^{m-1}-1)$ is used ($j=m-2$) or the already proved
  $\ell_{2,j+1}$ ($j\le m-3$) — decreasing $j$ is essential, and the order in the text is correct.
- $L_m(j,c\ge3)\leftarrow L_m(j,c-1)$, $X_m(c-1)$, $L_m(i>j,c)$
  (all $c$ completed in the previous $j$ round). The order is correct.
- $Y_m(2)\leftarrow L_m(1,2)$ ($m\ge3$; $\ell_{2,1}<y_2$),
  $Y_m(c\ge3)\leftarrow Y_m(c-1), X_m(c-1), L_m(\cdot,c)$.
  The order $X_m\to L_m\to Y_m$ is genuinely necessary and sufficient.
- Decomposition of the predecessor index: $x_c$, $\ell_{c,j}$, and $y_c$ all lie in $[p^{m-1},p^m)$, so
  the largest power is $p^{m-1}$, $k$ agrees with the claimed predecessor index, and $k>0$.

Suggestion for improving the exposition: in §3, after assuming $P(m-1)$, only the boundary values are written down, so the basis on which §5 uses
$X_{m-1}$ and $L_{m-1}$ is not visible at a glance. Since they are included in $P(m-1)$ this is not a logical error, but stating it in one sentence would be good.

## 4. Instantiation at representative values

### $p=5$, $m=2$ (no $L_2$ — checking the special branch $m=2$)

Base values $a(4)=8$, $a(3)=4$.

- $X_2$: $x_c=5c-1$, values $2^{c+2}$: $(4,8),(9,16),(14,32),(19,64),(24,128)$.
  Example $c=2$: the candidate $16$ has not appeared, since the only $s<10$ with $s_5(s)=5$ is $s=9$, so $q=2$.
- $Y_2$: $y_c=5c-2$, values $(3,4),(8,12),(13,24),(18,48),(23,96)$.
  $c=2$: predecessor $a(3)=4$, doubled to $8=a(4)$, blocked ($4<8$);
  tripled to $12$, which has not appeared, since the only candidates with $s_5(s)=4$ are $s=4$ ($a=8$) and $s=8$ (the index itself),
  so $q=3$. $c=3$: candidate $24$, $s_5(s)=5$, and the only candidates are $s=9$ ($a=16$) and
  $s=13$ (the index itself) — the branch $m=2$ with no candidate for $i\ge1$ genuinely operates.
  The same pattern holds for $c=4,5$. The theorem values $a(24)=128=2^7$ and $a(23)=96=3\cdot2^5$ agree.

### $p=7$, $m=3$ ($L_3$ exists only for $j=1=m-2$)

Starting from the $P(2)$ boundary values $a(48)=2048$, $a(47)=1536$.

- $X_3$: $x_c=49c-1$, values $2^{c+10}$: from $2048$ at $c=1$ to $131072=2^{17}$ at $c=7$.
- $L_3$: $\ell_{c,1}=49c-8$, values $3\cdot2^{c+8}$:
  $(90,3072),(139,6144),(188,12288),(237,24576),(286,49152),(335,98304)$.
  $c=2$: predecessor $u=41$, and by the case $c=6$ of $X_2$, $a(41)=2^{10}=1024$;
  doubled to $2048=a(48)$, blocked ($48<90$); tripled to $3072$, which has not appeared, since the only candidates with $s_7(s)=12$ are
  $s=48$ ($a=2048$), $s=96$ ($>90$), and $s=90$ (the index itself), so $q=3$.
  $c=3$: candidate $6144$, $s_7(s)=13$, and the only candidates are $s=97=x_2$ ($a=4096$, a power of $2$),
  $s=145$ ($>139$), and $s=139$ (the index itself), so $q=2$.
- $Y_3$: $y_c=49c-2$, values $9\cdot2^{c+7}$ for $c\ge2$:
  $(96,4608),(145,9216),\dots,(341,147456=3^2\cdot2^{14})$.
  $c=2$: predecessor $1536$, doubled to $3072=a(90)$ ($\ell_{2,1}$, $90<96$), blocked —
  the reason $L_m$ must be proved before $Y_m$ genuinely appears;
  tripled to $4608$, and the candidates with $s_7(s)=12$, namely $48,96,90$, have values
  $2048$, $4608$ (the index itself), and $3072$ respectively, so it has not appeared and $q=3$.
  $c=3$: candidate $9216$, candidate indices $97$ (a power of $2$), $145$ (the index itself), and
  $139=\ell_{3,1}$ ($a=6144$, exponent of $3$ equal to $1<2$), so it has not appeared and $q=2$.

### Branches not covered by the representative values — additional check with $p=5$, $m=4$

There is no $L_m$ for $p=5,m=2$, and only $j=1$ for $p=7,m=3$, so
the branch $j\le m-3$ (predecessor from $L_{m-1}$, doubling blocked by $\ell_{2,j+1}$) and
the exclusion for $i>j$ are not instantiated. Checked with $p=5,m=4$, $j=1$:

- $\ell_{2,1}=244$, target $3^2\cdot2^9=4608$. The predecessor $u=119$ is the index with $c=5$ in $L_3$,
  $a(119)=3\cdot2^9=1536$, and tripling gives the target value.
  Doubling gives $3072=a(224)=a(\ell_{2,2})$, and $224<244$, so it is blocked (using decreasing order).
  Excluding candidates: the only candidates with $s_5(s)=12$ are $124$ (a power of $2$), $248$ ($>244$),
  $244$ (the index itself), and $224$ ($a=3072$, exponent of $3$ equal to $1<2$).
- $c=3,j=1$: $\ell_{3,1}=369$, target $3^2\cdot2^{10}=9216$,
  and the candidates with $s_5(s)=13$ are $249=x_2$ (a power of $2$), $373$ ($>369$),
  $369$ (the index itself), and $349=\ell_{3,2}$ ($a=6144$, exponent of $3$ equal to $1<2$).
  The exclusion for $i>j$ genuinely operates.

## 5. Independent simulation

The definition was reimplemented directly, without looking at `verify.py`
(decomposition by the largest power of $p$, trying primes $q\ne p$ in increasing order and
choosing the first product that has not appeared, enforcing distinctness with a seen set).

- $p=5$, $n\le624$: distinctness at every index,
  $v_5(a(n))=v_5(n)$, and $\Omega(a(n))=s_5(n)-1+v_5(n)$ ($\Omega$ computed
  directly by factorization) all hold. Boundary values $a(4)=8,a(24)=128,a(124)=2048,
  a(624)=32768$; $a(3)=4,a(23)=96,a(123)=2304,a(623)=55296$.
  All values in $X_m,Y_m$ ($m=2,3,4$) and the 12 values in $L_m$ agree with the formulas.
- $p=7$, $n\le342$: the same invariants and distinctness hold.
  $a(6)=32,a(48)=2048,a(342)=131072$; $a(5)=16,a(47)=1536,a(341)=147456$.
  All values in $X_m,Y_m$ ($m=2,3$) and the 6 values in $L_3$ agree.
- The chosen $q$ also agrees with the claims in the proof: $q=2$ for $X_m$, $L_m(c\ge3)$, and $Y_m(c\ge3)$,
  and $q=3$ for $L_m(c=2)$ and $Y_m(c=2)$ (checked at every index in the tables above).
- The candidate sets of Lemma 2 match exhaustively (see §2 above).

Core of the reimplementation:

```python
for n in range(1, N+1):
    pe = 1
    while pe*p <= n: pe *= p
    k = n - pe
    if k == 0:
        a[n] = n
    else:
        for q in PRIMES:          # primes in increasing order
            if q == p: continue
            if q*a[k] not in seen:
                a[n] = q*a[k]; break
    assert a[n] not in seen
    seen.add(a[n])
```

## Verdict

The proof is complete. The equality cases in the enumeration of candidates, the dependencies from decreasing $j$ and increasing $c$,
the special branch $m=2$, and the precedence of the indices blocking doubling ($\ell_{2,1}<y_2$, etc.) were all
confirmed to genuinely hold at the representative values and in the additional example, with no counterexample and no missing candidate.
All that remains is the expository improvement of making explicit, in §5, the use of $X_{m-1}$ and $L_{m-1}$ from $P(m-1)$.
