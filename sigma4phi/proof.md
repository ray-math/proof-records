# Even solutions of σ(n) = 4φ(n) with three distinct prime factors

Author: Hoechang Ray Kim. Date: 2026-12-30.

## Theorem

Let $n = 2^e p^a q^b$ with $e \ge 1$, $p < q$ odd primes, $a, b \ge 1$,
and put $M = 2^{e+1} - 1$. If $\sigma(n) = 4\varphi(n)$ then $a = b = 1$ and

$$(p-1-2M)(q-1-2M) = 4M(M+1). \tag{*}$$

Conversely, for every $e \ge 1$ and odd primes $p < q$ satisfying $(*)$,
$n = 2^e p q$ satisfies $\sigma(n) = 4\varphi(n)$. Hence these solutions
are exactly parametrized, for each fixed $e$, by the divisors
$u \mid 4M(M+1)$ with $p = 2M+1+u$ and $q = 2M+1 + 4M(M+1)/u$ both prime
($u$ is then automatically even and positive; see the end of the proof).

This closes the one case left open in the classification of
$\varphi(n) \mid \sigma(n)$ with $\omega(n) \le 3$ by Broughan–Zhou (2014),
who treated quotient $4$ with $n$ even and $\omega(n) = 2$ (their Lemma 13)
and quotient $4$ with $n$ odd and $\omega(n) = 3$ (their Lemma 14), but
left quotient $4$, $n$ even, $\omega(n) = 3$ unresolved, recording only
that the solutions they found had the form $2^e p q$. The infinitude of
solutions is not addressed here and remains open.

## Proof

Write $h(r^s) = \sigma(r^s)/\varphi(r^s)
= \bigl(\frac{r}{r-1}\bigr)^2 (1 - r^{-(s+1)})$ for a prime $r$.
Since $\sigma(2^e)/\varphi(2^e) = 4 - 2^{1-e}$, the equation
$\sigma(n) = 4\varphi(n)$ is equivalent to

$$h(p^a) h(q^b) = 1 + \frac1M. \tag{1}$$

As $h(r^s) \ge \frac{r+1}{r-1} = 1 + \frac{2}{r-1}$ with equality iff
$s = 1$, (1) gives $p, q > 2M+1$; in particular $p \ge 11$.
Also $h(r^s) < \bigl(\frac{r}{r-1}\bigr)^2$, so with $q > p$,
$1 + \frac1M < \bigl(\frac{p}{p-1}\bigr)^4$. If $p \ge 4M+3$ then
$p-1 \ge 4M+2$ and
$\bigl(1 + \frac{1}{4M+2}\bigr)^4 < 1 + \frac1M$ (the difference is
$\frac{32M^3+80M^2+63M+16}{16M(2M+1)^4} > 0$), a contradiction. Hence

$$2M+1 < p \le 4M+1, \qquad v_2(p+1) \le e+1, \tag{2}$$

the second because $2^{e+2} < p+1 \le 2^{e+3}-2$ contains no multiple of
$2^{e+2}$. Put $u = p-1-2M$; $u$ is even and $u \ge 2$.

Clearing denominators in (1) with $S_p = \sigma(p^a)$,
$S_q = \sigma(q^b)$ gives

$$M S_p S_q = (M+1) p^{a-1} q^{b-1} (p-1)(q-1), \tag{3}$$

so $M \mid (p-1)(q-1)$ (the prime factors of $M$ are $< p < q$), and with
$t = (p-1)(q-1)/M$,

$$S_p S_q = (M+1) p^{a-1} q^{b-1} t. \tag{4}$$

Valuations in the equivalent form
$M(p^{a+1}-1)(q^{b+1}-1) = (M+1)p^{a-1}q^{b-1}(p-1)^2(q-1)^2$ give

$$v_q(p^{a+1}-1) = b-1, \qquad
  v_p(q^{b+1}-1) = a-1 + 2v_p(q-1). \tag{5}$$

### First reductions

**$p \nmid q-1$.** Otherwise LTE in (5) gives
$v_p(b+1) = a-1+s$ where $s = v_p(q-1) \ge 1$. If $b = 1$ this is
$0 \ge a$, impossible. If $b \ge 2$ then $q^{b-1} \mid p^{a+1}-1$ gives
$b \le a+1$, so $p^{a-1+s} \le b+1 \le a+2$, impossible for $p \ge 11$.
Hence $s = 0$ and

$$v_q(S_p) = b-1, \qquad v_p(S_q) = a-1. \tag{6}$$

**$a = 1 \Rightarrow b = 1$.** If $b \ge 2$ then $q^{b-1} \mid p^2-1$
with $q > p$ odd, impossible.

So assume $a \ge 2$ and derive a contradiction. Write
$A' = S_p/q^{b-1}$, $B' = S_q/p^{a-1}$; by (4), $A'B' = (M+1)t$, and

$$v_2(S_p) + v_2(S_q) = e+1 + v_2(p-1) + v_2(q-1), \tag{7}$$

so $a, b$ are not both even. If $b \ge 2$ then $b \le a$: otherwise
$q^a \mid S_p$, but
$S_p < p^a \frac{p}{p-1} = p^a(1 + \frac1{p-1})
\le p^a(1 + \frac{2a}{p}) \le p^a(1+\frac2p)^a = (p+2)^a \le q^a$,
a contradiction.

### The case $b = 1$, and a bound for $q$

Let $H = h(q^b) = (M+1)/(M h(p^a))$ and $L = (H+1)/(H-1)$. Substituting
$h(p^a) = S_p/(p^{a-1}(p-1))$ gives

$$L = 1 + \frac{2M(p^{a+1}-1)}{K p^{a-1} + M},
\qquad K = (M+1)(p-1)^2 - M p^2 = M(2u-1) + u^2 \ge 3M+4. \tag{8}$$

If $b = 1$ then $H = (q+1)/(q-1)$, so $q = L$ and
$B' = (q+1)/p^{a-1}$ satisfies, using $K + Mp^2 = (M+1)(p-1)^2$,

$$B' = \frac{2(M+1)(p-1)^2}{K p^{a-1} + M}. \tag{9}$$

If $a \ge 3$ the denominator is $\ge K p^2 \ge (3M+4)p^2$ while the
numerator is $< 2(M+1)p^2$, so $B' < 1$, impossible. If $a = 2$ then
$Kp + M = (p-1)(pu - M)$, so $B'(pu-M) = 2(M+1)(p-1)$. Here $pu-M$ is odd
and $> p-1$ (as $u \ge 2$), but an odd divisor of $2^{e+2}(p-1)$ divides
$p-1$: contradiction. Thus $b \ge 2$.

Then $\frac{q+1}{q-1} < H < \bigl(\frac{q}{q-1}\bigr)^2$, so
$L < q < L + \frac12$. From (8), $L < 1 + \frac{2Mp^2}{K} < 1 + \frac{2p^2}{3}$,
hence for $p \ge 11$,

$$q < p^2, \qquad q+1 < p^2. \tag{10}$$

### Cyclotomic localization

Now $a, b \ge 2$. Let $c = \operatorname{ord}_q(p)$,
$d = \operatorname{ord}_p(q)$; then $c \mid a+1$, $d \mid b+1$, and
$c, d > 1$ since $q \nmid p-1$ and $p \nmid q-1$.

Zsigmondy's theorem gives $b+1 \le p-1$ and $a+1 < q$. Indeed, a primitive
prime divisor $r$ of $q^{b+1}-1$ (no exception occurs since $q$ is odd and
$b+1 \ge 3$) divides $S_q$, is odd, and does not divide $q-1$. If $r = p$
then $b+1 = d \mid p-1$. Else $r \mid B'$, and
$M A' B' = (M+1)(p-1)(q-1)$ with $r$ odd and $r \nmid q-1$ forces
$r \mid p-1$, so $b+1 = \operatorname{ord}_r(q) \mid r-1 \le p-2$.
The bound $a+1 < q$ is identical with the roles exchanged.

A prime $\ell \mid \Phi_n(x)$ satisfies $\operatorname{ord}_\ell(x) = n$
or $\ell \mid n$: if the order is $d_0 \mid n$, $d_0 < n$, then
$\Phi_n(x) \mid (x^n-1)/(x^{d_0}-1) = 1 + x^{d_0} + \dots + x^{n-d_0}
\equiv n/d_0 \pmod \ell$, so $\ell \mid n/d_0 \mid n$.
Since $S_p = \prod_{e \mid a+1,\, e > 1} \Phi_e(p)$ and $q \nmid e$ for
$e \mid a+1$ (as $e \le a+1 < q$), the only factor divisible by $q$ is
$\Phi_c(p)$; similarly for $p$. By (6),

$$q^{\,b-1} \mid \Phi_c(p), \qquad p^{\,a-1} \mid \Phi_d(q). \tag{11}$$

Also $\Phi_n(x) \le (x+1)^{\varphi(n)}$ for $x > 1$, from
$\Phi_n(x) = \prod_{(j,n)=1} (x - \zeta_n^j)$.

### Parity patterns

If $a$ is odd then $\varphi(c) \le (a+1)/2$ (if $c = a+1$, $c$ is even;
else $c \le (a+1)/2$ and $\varphi(c) \le c-1$), so by (11)

$$q^{b-1} \le (p+1)^{(a+1)/2} < (p+2)^{(a+1)/2} \le q^{(a+1)/2},
\qquad b \le \frac{a+1}{2}. \tag{12}$$

If $b$ is odd then $\varphi(d) \le (b+1)/2$, so by (10) and (11)

$$p^{a-1} \le (q+1)^{(b+1)/2} < (p^2)^{(b+1)/2} = p^{b+1},
\qquad a \le b+1. \tag{13}$$

Now case-split. Both even contradicts (7). Both odd gives
$b \le (a+1)/2$ and $a \le b+1$, so $a \le 3$, but $b \ge 3$ and
$b \le (a+1)/2 \le 2$, impossible. If $a$ is even and $b$ is odd, (13)
with $b \le a$ and parity gives

$$a = b+1 \ge 4. \tag{I}$$

If $a$ is odd and $b$ is even, (12) gives $2b \le a+1$, while
$\varphi(d) \le b$ and (11) give $p^{a-1} < p^{2b}$, i.e. $a \le 2b-1$
($a$ odd), so

$$a = 2b-1, \qquad b = \frac{a+1}{2}. \tag{II}$$

### Pattern (II) is impossible

Here $\varphi(d) = b$ (else $p^{2b-2} = p^{a-1} \le (q+1)^{\varphi(d)}
< p^{2\varphi(d)} \le p^{2b-2}$) and $\varphi(c) = (a+1)/2$ (else
$q^{(a-1)/2} = q^{b-1} \le (p+1)^{\varphi(c)} \le (p+1)^{(a-1)/2}
< q^{(a-1)/2}$). The latter forces $c = a+1$ (a proper divisor
$c \le (a+1)/2$ has $\varphi(c) \le c-1 \le (a-1)/2$), and
$\varphi(a+1) = (a+1)/2$ with $a+1$ even forces $a+1 = 2^k$, since any
odd prime factor would make $\varphi(a+1)/(a+1) < 1/2$. Thus
$2^k = c \mid q-1$ and $v_2(q-1) \ge k$.

But $a$ is odd, so LTE gives $v_2(S_p) = v_2(p+1) + v_2(a+1) - 1
= v_2(p+1) + k - 1$, while $b$ is even so $S_q$ is a sum of an odd number
of odd terms and $v_2(S_q) = 0$. Then (7) gives
$v_2(p+1) + k - 1 = e+1 + v_2(p-1) + v_2(q-1) \ge e+k+2$, i.e.
$v_2(p+1) \ge e+3$, contradicting (2).

### Pattern (I) is impossible

Here $d \mid b+1 = a$ and $\varphi(d) \le a/2$. If
$\varphi(d) \le a/2 - 1$ then $p^{a-1} \le (q+1)^{\varphi(d)}
< p^{2\varphi(d)} \le p^{a-2}$, impossible; so $\varphi(d) = a/2$,
which forces $d = a$ (a proper divisor $d \le a/2$ has
$\varphi(d) \le d-1 \le a/2-1$) and then $a = 2^k$, $k \ge 2$, as above.
Hence by (11),

$$p^{a-1} \mid \Phi_a(q) = q^{a/2} + 1, \tag{14}$$
$$q^{a-2} = q^{b-1} \mid S_p < \frac{p^{a+1}}{p-1} \le \frac{11}{10} p^a.
\tag{15}$$

If $a \ge 8$, (14) gives $q^{a/2} \ge p^{a-1} - 1 > p^{a-1}/2$; raising
to the power $2(a-2)/a$ gives
$q^{a-2} > p^{2(a-1)(a-2)/a}/4$ (since $2^{2(a-2)/a} < 4$). With (15),
$p^{(a^2-6a+4)/a} < 44/10$. But for $a \ge 8$ the exponent
$a - 6 + 4/a \ge 5/2$ and $p \ge 11$, so the left side exceeds $400$:
contradiction.

It remains $a = 4$, $b = 3$. Then $p^3 \mid q^2+1$ and
$A' = S_p/q^2 \le S_p/(p^3-1) < p+2$ (as
$(p+2)(p^3-1) - S_p = p^3-p^2-2p-3 > 0$ for $p \ge 11$), so $A' \le p+1$. Mod $p$,
$A' q^2 = S_p \equiv 1$ and $q^2 \equiv -1$, so $A' \equiv -1 \pmod p$
and $A' = p-1$. Thus $S_p = (p-1)q^2$, but mod $(p-1)$,
$S_p \equiv 5$ while the right side is $0$, so $p-1 \mid 5$,
contradicting $p \ge 11$.

Therefore $a \ge 2$ is impossible, so $a = b = 1$.

### Parametrization

With $a = b = 1$, (1) is $\frac{(p+1)(q+1)}{(p-1)(q-1)} = \frac{M+1}{M}$,
i.e. $M(p+1)(q+1) = (M+1)(p-1)(q-1)$. Substituting
$p = 2M+1+u$, $q = 2M+1+v$ turns this into $uv = 4M(M+1)$, which is
$(*)$. Conversely $(*)$ reverses the computation and gives
$\sigma(2^e p q) = 4\varphi(2^e p q)$. If $u, v$ were both negative then
$|u|, |v| < 2M$ and $uv < 4M^2 < 4M(M+1)$, impossible; so $u, v > 0$,
and $u, v$ are even since $p, q, M$ are odd. For fixed $e$ there are
only finitely many divisor pairs to check. ∎

## Examples

$e = 1$: $418 = 2 \cdot 11 \cdot 19$. $e = 2$: $3596 = 4 \cdot 29 \cdot 31$,
$3956 = 4 \cdot 23 \cdot 43$, $5396 = 4 \cdot 19 \cdot 71$,
$8636 = 4 \cdot 17 \cdot 127$. A divisor enumeration for $e \le 30$ finds
156 solutions, all of the form $2^e p q$ (see verify.py); $e = 23$ alone
has 33, matching the count recorded by Broughan–Zhou.

## References

- K. A. Broughan, D. Delbourgo, "On the ratio of the sum of divisors and
  Euler's totient function", J. Integer Sequences 16 (2013), Article 13.5.2.
- K. A. Broughan, Q. Zhou, "On the ratio of the sum of divisors and Euler's
  totient function II", J. Integer Sequences 17 (2014), Article 14.9.2.
- OEIS A068390: numbers $k$ with $\sigma(k) = 4\varphi(k)$.
