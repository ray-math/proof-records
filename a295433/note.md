# Linear-form divisibilities for a sporadic factorial ratio

Hoechang Ray Kim, 2026-12-31.

## Statement

Let

$$a(n)=\frac{(12n)!\,n!}{(8n)!\,(3n)!\,(2n)!}\qquad(n\ge 0),$$

the sequence recorded as A295433, one of the 52 sporadic integral
factorial ratios of height one. The A295431 entry records, for its own
sequence, divisibilities by linear forms and by products of linear
forms with explicit constants, and adds that similar results may hold
for all 52 sporadic ratios. This note proves the following explicit
instances for $a(n)$.

**Theorem.** For every integer $n\ge 0$:

1. $6n-1$, $12n-1$ and $8n+1$ each divide $a(n)$, and
   $$\frac{35\,a(n)}{(6n-1)(12n-1)(8n+1)}$$
   is an integer.
2. The four numbers
   $$\frac{a(n)}{12n-1},\qquad \frac{35\,a(n)}{12n-5},\qquad
     \frac{77\,a(n)}{12n-7},\qquad \frac{19019\,a(n)}{12n-11}$$
   are integers, where $19019=7\cdot 11\cdot 13\cdot 19$.
3. $$\frac{95095\,a(n)}{(12n-1)(12n-5)(12n-7)(12n-11)}$$
   is an integer, where $95095=5\cdot 7\cdot 11\cdot 13\cdot 19$.

The constants $35$ in (1) and $95095$ in (3) are best possible in the
sense that every prime factor is needed: for (3), the deficit
$v_p(\text{denominator})-v_p(a(n))$ equals $1$ for
$(p,n)=(5,3),(7,1),(11,7),(13,2),(19,12)$; for (1) it equals $1$ for
$(p,n)=(5,3)$ and $(7,6)$. These are checked in `certificate.py`.

For $n=0$ one has $a(0)=1$ and the claims are immediate
($95095/385=247$). Henceforth let $n\ge 1$, so all linear forms above
are positive.

## The floor-sum step function

For a prime $p$, the floor-sum formula for the exponent of $p$ in a
factorial gives

$$v_p(a(n))=\sum_{e\ge 1}\Bigl(
\Bigl\lfloor\frac{12n}{p^e}\Bigr\rfloor+
\Bigl\lfloor\frac{n}{p^e}\Bigr\rfloor-
\Bigl\lfloor\frac{8n}{p^e}\Bigr\rfloor-
\Bigl\lfloor\frac{3n}{p^e}\Bigr\rfloor-
\Bigl\lfloor\frac{2n}{p^e}\Bigr\rfloor\Bigr).$$

Writing $q=p^e$ and $\theta=\{n/q\}\in[0,1)$ for the fractional part,
$\lfloor kn/q\rfloor=k\lfloor n/q\rfloor+\lfloor k\theta\rfloor$, and
the coefficients satisfy $12+1-8-3-2=0$. Hence, with

$$g(\theta)=\lfloor12\theta\rfloor-\lfloor8\theta\rfloor
-\lfloor3\theta\rfloor-\lfloor2\theta\rfloor\qquad(0\le\theta<1),$$

we have the clean formula

$$v_p(a(n))=\sum_{e\ge 1} g\bigl(\{n/p^e\}\bigr). \tag{*}$$

A direct check on the intervals between the breakpoints
$0,\frac1{12},\frac18,\frac16,\frac14,\frac13,\frac38,\frac5{12},
\frac12,\frac7{12},\frac58,\frac23,\frac34,\frac56,\frac78,
\frac{11}{12},1$ shows that $g$ takes only the values $0$ and $1$,
and $g(\theta)=1$ exactly on

$$I=\Bigl[\frac1{12},\frac18\Bigr)\cup\Bigl[\frac16,\frac38\Bigr)\cup
\Bigl[\frac5{12},\frac12\Bigr)\cup\Bigl[\frac7{12},\frac58\Bigr)\cup
\Bigl[\frac56,\frac78\Bigr)\cup\Bigl[\frac{11}{12},1\Bigr). \tag{**}$$

In particular every summand in $(*)$ is nonnegative, so it suffices to
count, among the scales $e'\le e$ attached to a prime power dividing a
linear form, those for which $\{n/p^{e'}\}\in I$.

## The forms $12n-i$ for $i\in\{1,5,7,11\}$

Fix $i\in\{1,5,7,11\}$, a prime $p$, and put $e=v_p(12n-i)$. Since
$12n-i$ is odd and not divisible by $3$, either $e=0$ or $p\ge5$.
Assume $e\ge1$ and consider a scale $1\le e'\le e$, with $q=p^{e'}$,
$r\equiv n\pmod q$, $0\le r<q$, and $\theta=r/q=\{n/q\}$.
Since $q\mid 12n-i$ and $q\mid 12(n-r)$, we have $q\mid 12r-i$; write
$12r-i=mq$. Then $m\le 11$; $mq=12r-i$ is odd, so $m$ is odd; and
$mq\equiv -i\pmod 3$ with $3\nmid i$, so $3\nmid m$. Apart from the
exceptional case $r=0$ (which forces $q\mid i$ and $\theta=0$), this
gives $m\in\{1,5,7,11\}$ and

$$\theta=\frac{m+i/q}{12}.$$

The intervals of $I$ starting at $m/12$ for $m=1,5,7,11$ are
$[\frac1{12},\frac18)$, $[\frac5{12},\frac12)$,
$[\frac7{12},\frac58)$, $[\frac{11}{12},1)$, of lengths
$\frac1{24},\frac1{12},\frac1{24},\frac1{12}$. Hence if $q>2i$ then
$i/(12q)<1/24$ and $\theta\in I$, i.e. $g(\theta)=1$. Therefore

$$v_p(a(n))\ \ge\ \#\{1\le e'\le e : p^{e'}>2i\},$$

so the deficit $e-v_p(a(n))$ is at most the number of scales with
$p^{e'}\le 2i$, and we analyse those finitely many small scales
directly.

- **$i=1$.** Here $2i=2<p$, so there are no small scales and the
  deficit is $0$: $12n-1\mid a(n)$.
- **$i=5$.** Small scales require $p^{e'}\le10$, i.e. $(p,e')=(5,1)$
  or $(7,1)$. So the deficit is at most $1$ for $p\in\{5,7\}$ and $0$
  otherwise: $35a(n)/(12n-5)$ is an integer.
- **$i=7$.** Small scales require $p^{e'}\le14$, i.e. $e'=1$ and
  $p\in\{5,7,11,13\}$. For $p=5$: $5\mid12n-7$ gives $n\equiv1\pmod5$,
  so $\theta=1/5\in[\frac16,\frac38)$ and $g(\theta)=1$. For $p=13$:
  $13\mid12n-7$ gives $n\equiv6\pmod{13}$, so
  $\theta=6/13\in[\frac5{12},\frac12)$ and $g(\theta)=1$. Thus the
  deficit is at most $1$ for $p\in\{7,11\}$ and $0$ otherwise:
  $77a(n)/(12n-7)$ is an integer.
- **$i=11$.** Small scales require $p^{e'}\le22$, i.e. $e'=1$ and
  $p\in\{5,7,11,13,17,19\}$. For $p=5$: $5\mid12n-11$ gives
  $n\equiv3\pmod5$, so $\theta=3/5\in[\frac7{12},\frac58)$ and
  $g(\theta)=1$. For $p=17$: $17\mid12n-11$ gives $n\equiv8\pmod{17}$,
  so $\theta=8/17\in[\frac5{12},\frac12)$ and $g(\theta)=1$. Thus the
  deficit is at most $1$ for $p\in\{7,11,13,19\}$ and $0$ otherwise:
  $19019\,a(n)/(12n-11)$ is an integer.

This proves part (2), and the divisibility by $12n-1$ in part (1).

## The forms $6n-1$ and $8n+1$

**$6n-1$.** Let $e=v_p(6n-1)\ge1$; then $p\nmid 6$. At a scale
$q=p^{e'}$, $e'\le e$, write $r\equiv n\pmod q$, $0\le r<q$. Then
$q\mid 6r-1$, say $6r-1=mq$ with $m<6$; $mq$ is odd and
$mq\equiv2\pmod3$, and $r=0$ is impossible, so $m\in\{1,5\}$ and
$\theta=\{n/q\}=(m+1/q)/6$. Since $q\ge5$: if $m=1$ then
$\frac16<\theta\le\frac16+\frac1{30}<\frac38$; if $m=5$ then
$\frac56<\theta\le\frac56+\frac1{30}=\frac{13}{15}<\frac78$. Either
way $\theta\in I$. All $e$ scales contribute, so $v_p(a(n))\ge e$ and
$6n-1\mid a(n)$.

**$8n+1$.** Let $e=v_p(8n+1)\ge1$; then $p$ is odd. At a scale
$q=p^{e'}$, $e'\le e$, write $8r+1=mq$ with $r\equiv n\pmod q$,
$0\le r<q$. Then $1\le m\le8$ and $mq$ is odd, so
$m\in\{1,3,5,7\}$ and $\theta=(m-1/q)/8$ with $q\ge3$. Hence
$\theta$ lies in $[\frac1{12},\frac18)$, $[\frac13,\frac38)$,
$[\frac7{12},\frac58)$, $[\frac56,\frac78)$ respectively, all
subsets of $I$. All $e$ scales contribute, so $v_p(a(n))\ge e$ and
$8n+1\mid a(n)$.

## The two product statements

**Part (1).** Put $x=6n-1$, $y=12n-1$, $z=8n+1$. By the above,
$v_p(a(n))\ge\max(v_p(x),v_p(y),v_p(z))$ for every prime $p$. The
identities
$$y-2x=1,\qquad 4x-3z=-7,\qquad 2y-3z=-5$$
give: $\min(v_p(x),v_p(y))=0$ for all $p$;
$\min(v_p(x),v_p(z))=0$ for $p\ne7$ and $\le1$ for $p=7$;
$\min(v_p(y),v_p(z))=0$ for $p\ne5$ and $\le1$ for $p=5$.
If $p\notin\{5,7\}$, at most one of $v_p(x),v_p(y),v_p(z)$ is nonzero,
so their sum equals their maximum. If $p=5$ and $v_5(x)>0$ then
$v_5(y)=v_5(z)=0$; otherwise the sum exceeds the maximum by
$\min(v_5(y),v_5(z))\le1$. If $p=7$ and $v_7(y)>0$ then
$v_7(x)=v_7(z)=0$; otherwise the sum exceeds the maximum by
$\min(v_7(x),v_7(z))\le1$. In all cases
$v_p(xyz)\le v_p(a(n))+v_p(35)$, proving (1).

**Part (3).** Write $f_i=12n-i$ for $i\in\{1,5,7,11\}$. From the
analysis above, the deficit $v_p(f_i)-v_p(a(n))$ is at most $1$, and
is positive only for $(i,p)\in\{(5,5),(5,7),(7,7),(7,11),(11,7),
(11,11),(11,13),(11,19)\}$; in particular it is $0$ unless
$p\in\{5,7,11,13,19\}$, the prime divisors of $95095$.

For $p>5$: if $p$ divided two distinct factors $f_i,f_j$ it would
divide their difference, which lies in $\{2,4,6,10\}$; no prime
$p>5$ does. So at most one $v_p(f_i)$ is nonzero, the sum
$\sum_i v_p(f_i)$ equals that single value, and it exceeds
$v_p(a(n))$ by at most the corresponding deficit, which is at most
$1=v_p(95095)$ when $p\in\{7,11,13,19\}$ and $0$ otherwise.

For $p=5$: the residues $f_i\equiv2n-i\pmod5$ show that either a
single factor is divisible by $5$ (namely $f_5$, with deficit at most
$1$, or $f_7$, with deficit $0$ at $p=5$), or exactly the pair
$f_1,f_{11}$ is divisible by $5$. In the pair case both deficits at
$p=5$ are $0$, so $v_5(a(n))\ge\max(v_5(f_1),v_5(f_{11}))$, while
$\min(v_5(f_1),v_5(f_{11}))\le1$ because $f_1-f_{11}=10$ is not
divisible by $25$. Hence $\sum_i v_5(f_i)\le v_5(a(n))+1
=v_5(a(n))+v_5(95095)$.

For $p\in\{2,3\}$ every $f_i$ is prime to $p$. This proves (3). $\square$

## Remarks on scope

The argument is the standard floor-sum method for factorial ratios;
what is new here is only the explicit list of linear forms and sharp
constants for this particular ratio, in the direction suggested by
the similar-results remark in the A295431 entry. The same method with
larger $i$ coprime to $12$ would give further product constants, at
the cost of more small-scale case analysis; that is not attempted
here.
