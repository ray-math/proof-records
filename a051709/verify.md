# A051709 adversarial verification of the proof

## Verdict

**Pass.** No mathematical errors. The theorem (for $k\ge3$ there are finitely many solutions, $n\le(k-1)^3$, with equality only for $n=p^3$) and the numerical table were both independently confirmed. The two minor points below are not gaps in the proof.

## Preliminaries

- Prime powers: $\sigma(p^a)+\varphi(p^a)-2p^a=(1+\cdots+p^a)+(p^a-p^{a-1})-2p^a=1+\cdots+p^{a-2}$ ($0$ for $a=1$, $1$ for $a=2$). $u(p^a)=1+\cdots+p^{a-1}$ and $v(p^a)=p^{a-1}$ are also correct.
- Multiplicative decomposition $(*)$: expanding $\sigma(mt)=(m+u(m))(t+u(t))$ and $\varphi(mt)=(m-v(m))(t-v(t))$, the $mt$ terms cancel, giving $f(mt)=tf(m)+mf(t)+u(m)u(t)+v(m)v(t)$. Correct. Also checked numerically exhaustively for coprime $m,t\le300$.

## Case 1: $\omega=1$, $n=p^a$

- If $k\ge3$ then $a\ge3$ ($f(p)=0$, $f(p^2)=1$). $k-1=p+\cdots+p^{a-2}\ge p^{a-2}$, $(k-1)^3\ge p^{3a-6}\ge p^a=n$ ($3a-6\ge a\iff a\ge3$). Correct.
- Equality: for $a=3$, $k-1=p$, $n=p^3$, $k=p+1\ge3$, giving actual equality. For $a>3$, $k-1>p^{a-2}$ and $3a-6>a$, so both steps are strict. The equality condition is exact.

## Case 2: $\omega=2$, $n=p^aq^b$

- If $a=b=1$, $(*)$ gives $f=2$, so exclusion is correct. Swapping names to assume $a\ge2$ is legitimate (this designation is key since the bound is asymmetric, but it is justified).
- All term-by-term bounds are correct: $q^bf(p^a)\ge p^{a-2}q^b=A$ (equality at $a=2$), $p^af(q^b)\ge0$, $v(p^a)v(q^b)=B$ exactly, $u(p^a)\ge p^{a-1}+1$ (equality at $a=2$), $u(q^b)\ge q^{b-1}$ (equality at $b=1$), so the product is $\ge B+q^{b-1}\ge B+1$. Combining, $f\ge A+2B+1$.
- AM-GM: $k-1\ge A+B+B\ge3(AB^2)^{1/3}$ is correct. $AB^2=p^{3a-4}q^{3b-2}\ge p^aq^b=n$ ($2a-4\ge0$, $2b-2\ge0$). Hence $n\le((k-1)/3)^3<(k-1)^3$. Strictness comes from the $1/3$ factor, so it holds regardless of equality in AM-GM. (Note: in fact $A=B\Rightarrow p=q$, so AM-GM itself is always strict too, but this is not needed.)

## Case 3: $\omega\ge3$

- $\sigma(n)/n=\prod(1+1/p+\cdots+1/p^a)\ge\prod(1+1/p)$ (factor by factor, all positive), $\varphi(n)/n=\prod(1-1/p)$. Since $\prod(1+x_p)+\prod(1-x_p)=2(1+e_2+e_4+\cdots)\ge2+2e_2$, we get $f\ge2ne_2=2\sum_{p<q}n/(pq)$. Correct (the terms from $e_4$ onward are nonnegative).
- Keeping only the 3 pair terms for three prime factors $p,q,r$, and AM-GM giving $2(\frac{n}{pq}+\frac{n}{pr}+\frac{n}{qr})\ge6(n^3/(pqr)^2)^{1/3}$, are both correct. Since $pqr\mid n$, $n=pqrs$ and $n^3/(pqr)^2=ns^2\ge n$. Hence $f\ge6n^{1/3}$.
- $k-1\ge6n^{1/3}-1>n^{1/3}$: obvious since $n\ge30$, but the one-line justification is omitted (not a gap). Cubing gives the strict inequality $n<(k-1)^3$.

## Conclusion and remarks

- In all three cases $n\le(k-1)^3$, with equality only for $a=3$ in Case 1. The finiteness conclusion is correct.
- The infinite families for $k=0,1,2$ (primes, prime squares, products of two distinct primes) are correct.
- The novelty claim is outside the scope of this verification (the document itself marks it only at the level of "no proof found").

## Independent numerical reimplementation

Without using the original `verify.py` (linear sieve), this was reimplemented using a smallest-prime-factor sieve plus the factorization formulas $\varphi=n\prod(1-1/p)$ and $\sigma=\prod\frac{p^{a+1}-1}{p-1}$ for each $n$. This implementation itself was verified against direct computation of divisor sums and counts of coprime residues for $n\le2000$.

Exhaustive results for $n\le2{,}000{,}000$, 0 violations:

- $f(n)\ge0$ throughout; $f(n)\ge3\Rightarrow n\le(f(n)-1)^3$.
- All intermediate bounds also confirmed: if $\omega=2$ with a squared factor, $f\ge A+2B+1$ and $(f-1)^3\ge27AB^2\ge27n$; if $\omega\ge3$, $f\ge2\sum n/(pq)$, $f^3\ge216n$, and $n<(f-1)^3$; if $\omega=2$ and squarefree, $f=2$.
- $\max n/(f(n)-1)^3=1$ exactly, and the equality cases agree exactly with the 30 prime cubes.
- The table of solutions for $3\le k\le30$ agrees entry by entry with the table in proof.md (e.g. $k=8$: 12, 343; $k=12$: 28, 45, 1331; $k=20$: 24, 30, 117, 245, 6859; no solutions for $k=5,11,19,21,23,27$). Completeness is guaranteed by the bound $n\le29^3=24{,}389$.

## Minor points

1. The statement in the numerical section of proof.md that "the sieve was checked against direct computation for $n\le500$" has no corresponding code in the current `verify.py` file (it may have been a separate run). The independent reimplementation above replaces this with a check for $n\le2000$, so there is no effect on the reliability of the results.
2. The justification for $6n^{1/3}-1>n^{1/3}$ in Case 3 is omitted — one line, $n\ge2\cdot3\cdot5$, would suffice.
