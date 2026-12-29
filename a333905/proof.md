# A333905: closed form, with a correction to Barker's recurrence

Author: Hoechang Ray Kim, 2026-12-29.

## Statement

Let $a$ be the lexicographically earliest sequence of distinct positive
integers such that for every $n\ge1$, $a(n)$ divides the decimal
concatenation of $a(n+1)$ and $a(n+2)$ (OEIS A333905).

**Theorem.** $a(1),\dots,a(8)=1,2,3,4,5,6,10,8$, and for $k\ge0$
$$a(2k+7)=10\cdot2^k,\qquad a(2k+8)=8\cdot2^k.$$
In particular $a(n)=2a(n-2)$ for $n>8$. Barker's conjectured range
$n>6$ is false as stated, since $a(8)=8\ne2a(6)=12$; the generating
function conjectured by Barker does hold, as it is the generating
function of the sequence above.

## Proof

Write $x\Vert y=x\cdot10^{d(y)}+y$ for concatenation, $d(y)$ the number
of decimal digits. Let $b$ be the sequence in the theorem. First $b$
is admissible: its terms are distinct (tail terms are $\ge8$; the two subsequences $10\cdot2^k$ and $8\cdot2^k$ are injective and disjoint, since $10\cdot2^k=8\cdot2^j$ would give $5=2^{j-k+2}$), the first six divisibilities are
$1\mid23$, $2\mid34$, $3\mid45$, $4\mid56$, $5\mid610$, $6\mid108$, and
for $n\ge7$, $b(n+2)=2b(n)$, so we need $b(n)\mid b(n+1)10^{d(b(n+2))}$.
If $b(n)=10\cdot2^k=5\cdot2^{k+1}$ then $b(n+1)=8\cdot2^k=2^{k+3}$, and
$2^{k+3}10^d$ is divisible by $5\cdot2^{k+1}$ for $d\ge1$. If $b(n)=8\cdot2^k$ then $b(n+1)=20\cdot2^k$ and
$b(n+1)10^d/b(n)=25\cdot10^{d-1}$, an integer for $d\ge1$. So $b$ satisfies every condition, the set of admissible
sequences is nonempty, and a lexicographically earliest one $a$ exists
by successive minimization; $a$ is lexicographically at most $b$.

We prove $a(m)=b(m)$ by induction on $m$. Given $a(i)=b(i)$ for $i<m$,
the forcing arguments below give $a(m)\ge b(m)$; if $a(m)>b(m)$ then
$m$ is the first index where $a$ and $b$ differ, contradicting
$a\le_{\mathrm{lex}}b$. Hence $a(m)=b(m)$.

For $n\le6$: if the first $n-1$ terms are $1,\dots,n-1$, the next term
is a positive integer distinct from them, hence at least $n=b(n)$.

For $a(7)$: the condition at $n=5$ is $5\mid6\Vert a(7)=6\cdot10^{d}+a(7)$,
and $5\mid6\cdot10^{d}$, so $5\mid a(7)$. An unused multiple of $5$ is at least $10=b(7)$.

For $a(8)$: the only unused positive integer below $8$ is $7$, and the
condition at $n=6$ would give $6\mid10\Vert7=107$, false. So
$a(8)\ge8=b(8)$.

Now suppose, by the induction hypothesis, the terms agree with $b$
through the pair $a(2k+7)=10\cdot2^k$, $a(2k+8)=8\cdot2^k$ for some
$k\ge0$, and let $x=a(2k+9)$. The condition at $n=2k+7$ is
$$10\cdot2^k\ \big|\ (8\cdot2^k)\Vert x=2^{k+3}10^{d(x)}+x.$$
Since $2^{k+3}10^{d(x)}$ is divisible by $10\cdot2^k=5\cdot2^{k+1}$
(as $d(x)\ge1$), this forces $10\cdot2^k\mid x$. The smallest unused
multiple of $10\cdot2^k$ is $20\cdot2^k=10\cdot2^{k+1}=b(2k+9)$, since
$10\cdot2^k$ itself is used and no smaller multiple is unused
(multiples below it other than itself are $0$; the only positive
multiple below $20\cdot2^k$ is $10\cdot2^k$).

Next, by the induction hypothesis $a(2k+9)=10\cdot2^{k+1}$; let $y=a(2k+10)$. The condition at
$n=2k+8$ is
$$8\cdot2^k\ \big|\ (10\cdot2^{k+1})\Vert y=5\cdot2^{k+2}10^{d(y)}+y,$$
and $5\cdot2^{k+2}10^{d(y)}$ is divisible by $8\cdot2^k=2^{k+3}$, so
$8\cdot2^k\mid y$. The smallest unused multiple of $8\cdot2^k$ is
$16\cdot2^k=8\cdot2^{k+1}=b(2k+10)$.

This completes the induction, so $a=b$. Finally, Barker's conjectured
generating function $x(1+2x+x^2-x^4-2x^5-4x^7)/(1-2x^2)$ holds: from the
closed form,
$\sum_{n\ge1}a(n)x^n=(x+2x^2+3x^3+4x^4+5x^5+6x^6)+x^7(10+8x)/(1-2x^2)$,
and putting this over the denominator $1-2x^2$ gives numerator
$x+2x^2+x^3-x^5-2x^6-4x^8=x(1+2x+x^2-x^4-2x^5-4x^7)$. ∎

## Novelty note

Checked 2026-12-29: OEIS entry and history (conjecture unchanged since
2021-10-26), Left to Solve item page directly (accepted proof covers
only the refutation of Barker's range; "the problem itself is not
solved"), GitHub (joeis conjectural implementation and the refutation
dossier only), arXiv and SSRN (nothing), Formal Conjectures (0 hits),
Palomar API (empty), Zenodo (index search `site:zenodo.org A333905`
returned no results on 2026-12-29; direct site search was blocked by
403 in an earlier check, so this is an index-level check), framing
literature and sibling A085946 (no transfer found). Classification:
apparently open; novelty is at the "no proof found" level, not a proof
that none exists.
