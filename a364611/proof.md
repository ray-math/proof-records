# Proof of the D(p) boundary formulas (prime $p \ge 5$)

## Theorem

For a prime $p \ge 5$, let $a_p$ denote the terms of the sequence $D(p)$ defined by the rule below.
Then for every $m \ge 1$,

$$
a_p(p^m-1) = 2^{(p-1)m-1}, \qquad
a_p(p^m-2) = 3^{\,m-1}\cdot 2^{(p-2)m-1}.
$$

In particular, for A364611 $= D(5)$,
$a(5^m-1)=2^{4m-1}$ and $a(5^m-2)=3^{m-1}\cdot 2^{3m-1}$.

Scope: no claim of novelty is made. Nor is permutativity (surjectivity) claimed.
The case $p=3$ is excluded, since the prime $3$ that would be multiplied in is forbidden there and the second formula takes a different form
(this proof uses $2,3 \ne p$).

## 1. Definition and invariants

Write $n \ge 1$ as $n = p^e + k$ (where $p^e$ is the largest power of $p$ not exceeding $n$,
and $0 \le k < (p-1)p^e$).

- If $k=0$, then $a(n)=n$;
- if $k>0$, then $a(n)$ is the smallest number of the form
  $q\,a(k)$ ($q$ a prime other than $p$) that does not appear among $a(1),\dots,a(n-1)$.

Since $k<n$, this defines $a$ inductively, and since there are infinitely many candidates for $q$, a choice is possible.
Henceforth write $a=a_p$. Let $v_p$ be the $p$-adic valuation, $\Omega$ the number of prime factors counted with multiplicity, and $s_p$ the sum of the base-$p$ digits ($s_p(0)=0$).

**Lemma 1 (invariants).** For every $n\ge1$,

$$
v_p(a(n)) = v_p(n), \qquad \Omega(a(n)) = s_p(n)-1+v_p(n),
$$

and $a(1),\dots,a(n)$ are distinct.

*Proof.* Induction on $n$. For $n=1$, $a(1)=1$, so this is trivial.
Assume the invariants and distinctness hold for indices smaller than $n$.

First, distinctness: if $k>0$, $a(n)$ differs from the previous terms by construction.
If $k=0$, i.e. $n=p^e$, and $t<n$ with $a(t)=p^e$, then by the inductive hypothesis
$v_p(t)=e$, so $p^e \mid t$, i.e. $t \ge p^e=n$, a contradiction.

Now the invariants. If $k=0$, then $a(n)=p^e$ and $s_p(n)=1$, so both hold.
If $k>0$, then $a(n)=q\,a(k)$ with $q\ne p$ prime, so
$v_p(a(n))=v_p(a(k))=v_p(k)$ and
$\Omega(a(n))=1+\Omega(a(k))=s_p(k)+v_p(k)$.
It therefore suffices to show the following two identities.

(i) $v_p(k)=v_p(n)$. If $v_p(k)<e$, then from $n=p^e+k$ and the standard
properties of valuations, $v_p(n)=v_p(k)$.
If $v_p(k)\ge e$, then $p^e\mid k$ and $0<k<(p-1)p^e$, so
$k=t p^e$ ($1\le t\le p-2$). Then $n=(t+1)p^e$ with
$2\le t+1\le p-1$, so $v_p(n)=e$, and since $t<p$, $v_p(k)=e$.

(ii) $s_p(n)=s_p(k)+1$. Writing $k=d p^e+r$ ($0\le r<p^e$),
since $k<(p-1)p^e$ we have $d\le p-2$ and $s_p(k)=d+s_p(r)$,
while $n=(d+1)p^e+r$, so $s_p(n)=d+1+s_p(r)$. ∎

**Corollary (digit sum forced).** If $V=2^A3^B$ and $a(s)=V$, then
$s_p(s)=A+B+1$.

*Proof.* Since $p\ge5$, $v_p(V)=0$, so by Lemma 1, $v_p(s)=0$ and
$A+B=\Omega(V)=s_p(s)-1$. ∎

## 2. Digit-sum bound and enumeration of candidates

**Lemma 2.** Let $m\ge2$, $2\le c\le p$, and $s<c\,p^{m-1}$.

- If $s_p(s)=(c-1)+(m-1)(p-1)$, then $s=c\,p^{m-1}-1$.
- If $s_p(s)=(c-2)+(m-1)(p-1)$, then
  either $s=(c-1)p^{m-1}-1$, or $s=c\,p^{m-1}-1-p^i$ for some $i$ ($0\le i\le m-2$).

*Proof.* Writing $s=d p^{m-1}+r$ ($0\le r<p^{m-1}$), we have $d\le c-1$ and
$s_p(s)=d+s_p(r)$. Each of the $m-1$ digits of $r$ (leading zeros allowed) is at most
$p-1$, so $s_p(r)\le(m-1)(p-1)$, with equality only when every digit is
$p-1$, i.e. $r=p^{m-1}-1$. Also, $s_p(r)=(m-1)(p-1)-1$ holds exactly when
precisely one digit is $p-2$ and the rest are $p-1$,
in which case $r=p^{m-1}-1-p^i$.

First case: $(c-1-d)+[(m-1)(p-1)-s_p(r)]=0$, so both terms are 0.
Second case: the same sum is 1, so either ($d=c-2$ and $s_p(r)$ maximal)
or ($d=c-1$ and $s_p(r)$ one less than maximal). ∎

## 3. The inductive statement

For $m\ge1$, let $P(m)$ be the following statement.

- $m=1$: $a(p-1)=2^{p-2}$, $a(p-2)=2^{p-3}$ (the case $m=1$ of the theorem).
- $m\ge2$: the following chain values hold ($1\le c\le p$).

$$
a(c p^{m-1}-1) = 2^{(p-1)(m-1)+c-2} \tag{X$_m$}
$$

$$
a(c p^{m-1}-2) =
\begin{cases}
3^{\,m-2}\,2^{(p-2)(m-1)-1} & (c=1),\\
3^{\,m-1}\,2^{(p-2)(m-1)+c-3} & (c\ge2).
\end{cases} \tag{Y$_m$}
$$

- $m\ge3$: the following values at auxiliary indices hold
  ($2\le c\le p$, $1\le j\le m-2$).

$$
a(c p^{m-1}-1-p^j) = 3^{\,m-1-j}\,2^{(p-2)(m-1)+c+j-3}.
\tag{L$_m$}
$$

The case $c=p$ of (X$_m$) is the first formula of the theorem, and the case $c=p$ of (Y$_m$) is the second.
Also, the case $c=1$ of (X$_m$) is the first formula with $m-1$ in place of $m$, and
the case $c=1$ of (Y$_m$) is the second formula with $m-1$.

**Base case $m=1$.** For $1\le n\le p-1$, $a(n)=2^{n-1}$:
$n=1$ is trivial, and for $2\le n\le p-1$ the largest power is $p^0=1$, so
$k=n-1$ and $a(k)=2^{n-2}$, and the candidate $2a(k)=2^{n-1}$ does not appear among the previous values
$2^0,\dots,2^{n-2}$, so the smallest $q$ is $2$.
In particular $a(p-1)$ and $a(p-2)$ have the desired values.

Now let $m\ge2$ and assume $P(m-1)$ holds. Then

$$
a(p^{m-1}-1)=2^{(p-1)(m-1)-1},\qquad
a(p^{m-1}-2)=3^{\,m-2}2^{(p-2)(m-1)-1}
$$

(if $m-1=1$ this is the base case; if $m-1\ge2$ it is the case $c=p$ of (X$_{m-1}$) and (Y$_{m-1}$)).
We prove the three steps below in this order: (X$_m$) → (L$_m$) → (Y$_m$).

## 4. Step 1: (X$_m$)

Put $x_c=c p^{m-1}-1$. The case $c=1$ is the assumption above.
For $c\ge2$, $x_c=p^{m-1}+x_{c-1}$ and $p^{m-1}\le x_c<p^m$, so
$a(x_c)=q\,a(x_{c-1})$ (with $q\ne p$ the smallest prime for which the product has not appeared).
By induction on $c$, assume $a(x_{c-1})=2^{(p-1)(m-1)+c-3}$.
If the candidate $2a(x_{c-1})=2^{(p-1)(m-1)+c-2}$ had appeared before $x_c$,
there would be $s<x_c$ with $a(s)$ equal to that value, and by the Corollary,
$s_p(s)=(p-1)(m-1)+c-1=(c-1)+(m-1)(p-1)$.
Since $s<c p^{m-1}$, Lemma 2 gives $s=x_c$, a contradiction.
Hence the candidate has not appeared, and the smallest $q$ is $2$. ∎

## 5. Step 2: (L$_m$), $m\ge3$

Put $\ell_{c,j}=c p^{m-1}-1-p^j$ and let the target value be
$V_{c,j}=3^{\,m-1-j}2^{(p-2)(m-1)+c+j-3}$.
We prove this in the order $j=m-2,m-3,\dots,1$, and for each $j$ in the order $c=2,\dots,p$.
In this order, the values at all $\ell_{c',i}$ with $i>j$ are already known.
Since $\ell_{c,j}=p^{m-1}+(\text{predecessor index})$ and
$p^{m-1}\le\ell_{c,j}<p^m$, $a(\ell_{c,j})$ is the value at the predecessor index multiplied by
a prime $q\ne p$.

**Case $c=2$.** The predecessor index is $u=p^{m-1}-1-p^j>0$.

- If $j=m-2$, then $u=(p-1)p^{m-2}-1$, so by the case $c=p-1$ of (X$_{m-1}$),
  $a(u)=2^{(p-1)(m-2)+p-3}$.
- If $j\le m-3$, then $m\ge4$ and $u$ is the index with $c=p$ in (L$_{m-1}$), so
  $a(u)=3^{\,m-2-j}2^{(p-2)(m-2)+p+j-3}$.

In both cases, simplifying the exponents gives $3a(u)=V_{2,j}$
($j=m-2$: $3\cdot2^{(p-1)(m-2)+p-3}=3\cdot2^{(p-2)(m-1)+m-3}$;
$j\le m-3$: the exponent of $2$ is $(p-2)(m-2)+p+j-3=(p-2)(m-1)+j-1$).
We show that $q=3$.

*($2a(u)$ has already appeared)* If $j=m-2$, then
$2a(u)=2^{(p-1)(m-1)-1}=a(p^{m-1}-1)$ and
$p^{m-1}-1<\ell_{2,m-2}$.
If $j\le m-3$, then at the already proved index $\ell_{2,j+1}<\ell_{2,j}$,
$a(\ell_{2,j+1})=3^{\,m-2-j}2^{(p-2)(m-1)+j}=2a(u)$.

*($3a(u)=V_{2,j}$ has not appeared)* Suppose $a(s)=V_{2,j}$ with $s<\ell_{2,j}$.
By the Corollary, $s_p(s)=(p-1)(m-1)$, and $s<2p^{m-1}$, so
by Lemma 2 (with $c=2$), either $s=p^{m-1}-1$ or
$s=2p^{m-1}-1-p^i$ ($0\le i\le m-2$).

- If $s=p^{m-1}-1$, then $a(s)$ is a power of $2$, whereas
  $V_{2,j}$ is divisible by $3^{\,m-1-j}$ ($m-1-j\ge1$), so they differ.
- If $i=0$, then $s=2p^{m-1}-2>\ell_{2,j}$ ($p^j\ge p\ge5>1$), a contradiction.
- If $i\ge1$, then $s=\ell_{2,i}$. If $i<j$ then $s>\ell_{2,j}$ and
  if $i=j$ then $s=\ell_{2,j}$, both contradictions; if $i>j$, the already known value
  $a(s)=V_{2,i}$ has exponent of $3$ equal to $m-1-i$, smaller than the $m-1-j$ in $V_{2,j}$,
  so they differ.

Hence $q=2$ is blocked and $q=3$ is available, so the smallest $q$ is $3$.

**Case $c\ge3$.** The predecessor index is $\ell_{c-1,j}$ for the same $j$
(already proved, since $c$ increases), and twice its value is $V_{c,j}$.
Suppose $a(s)=V_{c,j}$ with $s<\ell_{c,j}$. By the Corollary,
$s_p(s)=(p-1)(m-1)+c-2$, and $s<c p^{m-1}$, so
by Lemma 2, either $s=(c-1)p^{m-1}-1$ or
$s=c p^{m-1}-1-p^i$ ($0\le i\le m-2$).

- The first is $x_{c-1}$ from Step 1, so $a(s)$ is a power of $2$, whereas
  $V_{c,j}$ is divisible by $3$, so they differ.
- If $i=0$, then $s=c p^{m-1}-2>\ell_{c,j}$, a contradiction.
- If $i\ge1$, then $s=\ell_{c,i}$. If $i\le j$ then $s\ge\ell_{c,j}$,
  a contradiction, and if $i>j$ the already known value has a smaller exponent of $3$, so it differs.

Hence the doubled candidate has not appeared, and the smallest $q$ is $2$. ∎

## 6. Step 3: (Y$_m$) — excluding candidates for the second formula

Put $y_c=c p^{m-1}-2$. The case $c=1$ is the inductive assumption.
For $c\ge2$, $y_c=p^{m-1}+y_{c-1}$ and $p^{m-1}\le y_c<p^m$.

**For $c=2$, $q=3$.** We have $a(y_1)=3^{\,m-2}2^{(p-2)(m-1)-1}$.

*($2a(y_1)$ has already appeared)* $2a(y_1)=3^{\,m-2}2^{(p-2)(m-1)}$.
If $m=2$, this is $2^{p-2}=a(p-1)$, and $p-1<y_2$.
If $m\ge3$, this equals $a(\ell_{2,1})$ from Step 2, and
$\ell_{2,1}=2p^{m-1}-1-p<2p^{m-1}-2=y_2$.

*($3a(y_1)$ has not appeared)* $3a(y_1)=3^{\,m-1}2^{(p-2)(m-1)-1}$;
suppose $a(s)$ equals this value with $s<y_2$. By the Corollary,
$s_p(s)=(p-1)(m-1)$, so by Lemma 2 (with $c=2$) the candidates are
$s=p^{m-1}-1$ ($a(s)$ is a power of $2$, the target value is a multiple of $3$) or
$s=2p^{m-1}-1-p^i$. If $i=0$ then $s=y_2$, a contradiction, and
if $i\ge1$ (when $m\ge3$) then $s=\ell_{2,i}$, so by Step 2
the exponent of $3$ in $a(s)$ is $m-1-i\le m-2<m-1$, so it differs.
(If $m=2$, there is no candidate with $i\ge1$.)

Hence the smallest $q$ is $3$, and
$a(y_2)=3^{\,m-1}2^{(p-2)(m-1)-1}$.

**For $c\ge3$, $q=2$.** By induction with $c$ increasing, assume
$a(y_{c-1})=3^{\,m-1}2^{(p-2)(m-1)+c-4}$.
If the candidate $2a(y_{c-1})=3^{\,m-1}2^{(p-2)(m-1)+c-3}$ had appeared before
$y_c$, there would be $s<y_c$ with $a(s)$ equal to that value, and by the Corollary,
$s_p(s)=(p-1)(m-1)+c-2$. By Lemma 2, the candidates are
$s=(c-1)p^{m-1}-1=x_{c-1}$ ($a(s)$ is a power of $2$, the candidate is
a multiple of $3$) or $s=c p^{m-1}-1-p^i$.
If $i=0$ then $s=y_c$, a contradiction, and if $i\ge1$ then $s=\ell_{c,i}$, so by
Step 2 the exponent of $3$ in $a(s)$ is $m-1-i\le m-2<m-1$, so it differs
(if $m=2$, there is no candidate with $i\ge1$).
Hence the candidate has not appeared, and the smallest $q$ is $2$.

This establishes (Y$_m$), and the case $c=p$ is the second formula of the theorem.
This completes $P(m-1)\Rightarrow P(m)$, proving the theorem. ∎

## 7. Numerical verification

`verify.py` simulates the definition directly. For all primes $5\le p\le31$
($p=5,7,11,13,17,19,23,29,31$), it computed up to $n\le p^4-1$ and
checked the following (run on 2026-12-29, all passed).

- The two boundary formulas, for all $m=1,2,3,4$;
- the intermediate chain values in (X$_m$) and (Y$_m$), for all $m=2,3,4$;
- the values in the auxiliary statement (L$_m$), 438 indices in total for $m=3,4$;
- distinctness of the values and the invariants $v_p(a(n))=v_p(n)$ and
  $\Omega(a(n))=s_p(n)-1+v_p(n)$ for every simulated $n$ (2,170,704 indices in total)
  ($\Omega(a(n))$ and $v_p(a(n))$ are tracked through the construction, while
  $s_p(n)$ and $v_p(n)$ are computed directly from $n$).

Example: for $p=5$, $a(4)=8$, $a(24)=128$, $a(124)=2048$, $a(624)=32768$;
$a(3)=4$, $a(23)=96$, $a(123)=2304$, $a(623)=55296=3^3\cdot2^{11}$.
The verification is only an independent check; the proof is completed by the paper argument above.
