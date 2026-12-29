# Adversarial verification of the A333905 closed-form proof

Scope: `proof.md` and `verify.py` in this directory, checked independently
step by step (initial forcing, multiple forcing, lexicographic-minimality
argument, generating-function claim). The novelty note was not re-checked.

## Verdict

The theorem is **true**, and the proof strategy is sound, but the text as
written contains **one false assertion** and **one logical gap in the
induction structure**, plus a generating-function claim that is asserted
without the formula or derivation needed to support it. All three are
repairable in a few lines; none affects the conclusion.

| Step | Status |
|---|---|
| Candidate $b$ distinct | True, justification omitted (easy) |
| First six divisibilities | Correct |
| Admissibility, odd $n\ge7$ | Correct |
| Admissibility, even $n\ge8$ | **False claim as written; conclusion true, one-line repair** |
| Existence of lex-earliest $a$, $a\le_{\mathrm{lex}} b$ | Correct, details omitted (standard) |
| Forcing $a(1..6)$ | Correct |
| Forcing $a(7)\ge10$ | Correct |
| Forcing $a(8)\ge8$ | Correct only after $a(7)=10$ is already established (see induction gap) |
| Odd multiple forcing | Correct |
| Even multiple forcing | Correct only after $x=10\cdot2^{k+1}$ is already established (see induction gap) |
| Recurrence range $n>8$, Barker's $n>6$ false | Correct, and sharp |
| Barker generating function holds | True (verified below), but **not shown in `proof.md`** |
| `verify.py` | Runs and passes; finite sanity check only, with one coverage flaw |

## 1. The candidate sequence is admissible

$b = 1,2,3,4,5,6,10,8,20,16,40,32,\dots$ with
$b(2k+7)=10\cdot2^k$, $b(2k+8)=8\cdot2^k$ for $k\ge0$.

*Distinctness* (asserted without proof in `proof.md`; here is the missing
argument). The tail terms are $\ge8$, so none equals $1,\dots,6$. Each of
the two subsequences $10\cdot2^k$ and $8\cdot2^k$ is injective, and they
are disjoint: $10\cdot2^k=8\cdot2^j$ would give $5=2^{j-k+2}$, impossible.

*First six conditions*, recomputed: $1\mid23$, $2\mid34$, $3\mid45$,
$4\mid56$ ($56=4\cdot14$), $5\mid610$, $6\mid108$ ($108=6\cdot18$). Correct.

*Tail conditions.* For $n\ge7$, $b(n+2)=2b(n)$, so with
$d=d(b(n+2))$ the concatenation is $b(n+1)\cdot10^{d}+2b(n)$, and it
suffices to show $b(n)\mid b(n+1)\cdot10^{d}$.

- Odd $n=2k+7$: $b(n)=5\cdot2^{k+1}$, $b(n+1)=2^{k+3}$, and
  $2^{k+3}10^{d}/(5\cdot2^{k+1})=2^{d+2}5^{d-1}$, an integer for $d\ge1$.
  Correct as written.
- Even $n=2k+8$: `proof.md` says "$b(n+1)=20\cdot2^k$ is already
  divisible by $b(n)$." **This is false**: $20\cdot2^k/(8\cdot2^k)=5/2$,
  remainder $4\cdot2^k$ (e.g. $k=0$: $20\bmod 8=4$). The conclusion still
  holds because of the factor $10^d$ that the text discards:
  $20\cdot2^k\cdot10^{d}/(8\cdot2^k)=\tfrac52\cdot10^{d}=25\cdot10^{d-1}$,
  an integer for $d\ge1$. This is the one genuinely incorrect sentence in
  the proof; replacing it with the displayed computation repairs the step.

## 2. Lexicographic minimality: existence and the induction structure

Existence of a lexicographically earliest admissible $a$ "by successive
minimization" is correct but compressed. In full: having chosen
$a(1),\dots,a(m-1)$, choose $a(m)$ minimal among values that begin some
admissible sequence with that prefix (nonempty by induction, starting from
$b$). The resulting $a$ is admissible: distinctness at each pair and the
divisibility condition at each $n$ are properties of a finite prefix
(through $n+2$), and every finite prefix of $a$ extends to an admissible
sequence. Also $a\le_{\mathrm{lex}}b$ since $b$ is admissible.

**The gap.** The proof announces: "every admissible sequence agreeing with
$b$ up to some point has next term at least the corresponding term of $b$."
But two of the sub-arguments use more than agreement up to the preceding
term of the *pair* being treated:

- The $a(8)$ argument uses $a(7)=10$ exactly (it tests $6\mid10\Vert7$).
  An arbitrary admissible sequence agreeing with $b$ only through $a(6)=6$
  could a priori have $a(7)=15,20,\dots$; the argument as written does not
  address those. (In fact $a(8)=7$ is impossible then too, since
  $a(7)\Vert7=10a(7)+7$ is odd, hence not divisible by $6$ — but the proof
  does not say this.)
- The even multiple-forcing step begins "Next let $y$ be the term after
  $x=10\cdot2^{k+1}$," but the preceding paragraph only proved
  $x\ge10\cdot2^{k+1}$ for an arbitrary admissible sequence agreeing with
  $b$ through the pair $(10\cdot2^k,8\cdot2^k)$. Equality of $x$ does not
  follow for an arbitrary admissible sequence; it follows only for $a$
  itself, via $a\le_{\mathrm{lex}}b$.

So the induction must interleave the lexicographic comparison at *every
single step*, not once at the end. Repaired form: prove $a(m)=b(m)$ by
induction on $m$. Given $a(i)=b(i)$ for $i<m$, the forcing arguments below
give $a(m)\ge b(m)$; if $a(m)>b(m)$ then $m$ is the first index where $a$
and $b$ differ, contradicting $a\le_{\mathrm{lex}}b$. Hence $a(m)=b(m)$.
With this structure, the $a(8)$ step legitimately uses $a(7)=10$ and the
even step legitimately uses $a(2k+9)=10\cdot2^{k+1}$, both from the
induction hypothesis. The final sentence of `proof.md` ("at every step the
next term … is at least the next term of $b$, so $a=b$") gestures at this
but does not carry it out, and the announced claim about "every admissible
sequence" is, as literally stated and proved, not established for the even
positions. This is a presentational/logical gap, not a mathematical error:
the repaired induction goes through with the same forcing computations.

## 3. Initial forcing

- $n\le6$: if $a(1),\dots,a(n-1)=1,\dots,n-1$, then $a(n)$ is a positive
  integer distinct from them, so $a(n)\ge n=b(n)$. Correct (including the
  vacuous base $a(1)\ge1$).
- $a(7)$: the condition at $n=5$ is $5\mid6\cdot10^{d}+a(7)$ with
  $d=d(a(7))\ge1$; since $5\mid6\cdot10^{d}$, $5\mid a(7)$ (the text omits
  this half-step but it is immediate). A multiple of $5$ distinct from the
  used $5$ is $\ge10=b(7)$. Correct.
- $a(8)$: given $a(7)=10$ (induction hypothesis, per §2), the only unused
  positive integer below $8$ is $7$, and $10\Vert7=107$ is not divisible by
  $6$. So $a(8)\ge8=b(8)$. Correct.

## 4. Multiple forcing in the tail

Assume $a$ agrees with $b$ through $a(2k+8)=8\cdot2^k$ (and, for the second
step, through $a(2k+9)=10\cdot2^{k+1}$, per §2).

*Odd step.* The condition at $n=2k+7$ is
$10\cdot2^k\mid2^{k+3}10^{d(x)}+x$ where $x=a(2k+9)$.
$2^{k+3}10^{d(x)}/(5\cdot2^{k+1})=2^{d(x)+2}5^{d(x)-1}$ is an integer since
$d(x)\ge1$, so $10\cdot2^k\mid x$. As $x$ is positive and distinct from the
already-used $10\cdot2^k$, $x\ge20\cdot2^k=10\cdot2^{k+1}=b(2k+9)$.
Correct. (The text's phrase "smallest unused multiple" additionally needs
$10\cdot2^{k+1}$ itself unused; that follows from distinctness of $b$ and
agreement of the prefixes, but only the lower bound is needed.)

*Even step.* The condition at $n=2k+8$ is
$8\cdot2^k\mid5\cdot2^{k+2}10^{d(y)}+y$ where $y=a(2k+10)$ (using
$10\cdot2^{k+1}=5\cdot2^{k+2}$).
$5\cdot2^{k+2}10^{d(y)}/2^{k+3}=5^{d(y)+1}2^{d(y)-1}$ is an integer since
$d(y)\ge1$, so $8\cdot2^k\mid y$. As $y$ is positive and distinct from the
used $8\cdot2^k$, $y\ge16\cdot2^k=8\cdot2^{k+1}=b(2k+10)$. Correct.

No hidden dependence on the number of digits of $x$ or $y$ beyond
$d\ge1$, which always holds; leading-zero issues do not arise since terms
are positive integers and concatenation is defined via $d(\cdot)$.

## 5. Recurrence range and generating function

$a(n)=2a(n-2)$ for $n>8$ follows immediately from the closed form.
Barker's range $n>6$ is indeed false: $a(8)=8\ne12=2a(6)$ (while
$a(7)=10=2a(5)$ holds coincidentally, so $n>8$ is the sharp threshold of
this form). Correct.

The generating-function claim, however, is **not supported inside
`proof.md`**: Barker's formula is never quoted and no generating function
is computed, so "as it is the generating function of the sequence above"
is a non sequitur as written. The claim is nevertheless true. Barker's
conjectured g.f. (OEIS A333905, Colin Barker, Apr 09 2020; formula as
recorded in the OEIS entry) is
$$\frac{x\,(1+2x+x^2-x^4-2x^5-4x^7)}{1-2x^2}.$$
From the closed form,
$$\sum_{n\ge1}a(n)x^n
= \bigl(x+2x^2+3x^3+4x^4+5x^5+6x^6\bigr)
+ \frac{x^7(10+8x)}{1-2x^2},$$
and putting this over the denominator $1-2x^2$ gives numerator
$x+2x^2+x^3-x^5-2x^6-4x^8=x(1+2x+x^2-x^4-2x^5-4x^7)$, exactly Barker's.
So the g.f. claim holds, but `proof.md` should quote the formula and show
this computation (or drop the claim from the theorem).

## 6. Audit of `verify.py`

The script runs cleanly (`ok [1, 2, 3, 4, 5, 6, 10, 8, 20, 16, 40, 32, 80, 64]`).
What it actually checks:

- distinctness of the first 200 terms of $b$ and the divisibility
  condition for the first 198 indices — a finite sanity check of
  admissibility, not a proof for all $n$ (in particular it cannot catch
  the false "already divisible" sentence, since it tests the true
  concatenation condition, which holds);
- for $k<12$, the implication "if the concatenation condition holds for a
  candidate $x$ below the claimed next term, then $x$ is the required
  multiple" — again finite, and only the implication direction.

Coverage flaw: the forcing loops skip any $x$ with `x in b`, where `b` is
the full 200-term list, not the prefix used at stage $k$. In the odd loop
this skips $x=16\cdot2^k$ (the *future* term $b(2k+10)$), which is unused
at that stage and should be tested. I checked the skipped values
separately: $(8\cdot2^k\Vert16\cdot2^k)\bmod(10\cdot2^k)=6\cdot2^k\ne0$,
so they are not counterexamples — the script's conclusion is unaffected,
but as written it does not test everything it appears to test. The even
loop skips only already-used values. The script also does not test the
initial forcing ($a(7)$, $a(8)$), the lexicographic argument, or the
generating function. As independent confirmation it is therefore weak:
consistent with the theorem, but the proof must stand on §§1–5 above.

As an extra sanity check (not a proof), I brute-forced positions
$1$–$30$: at each position, no unused candidate smaller than $b(n)$
satisfies all divisibility conditions determined at that point. No
discrepancy found.

## Required corrections to `proof.md`

1. Replace "then $b(n+1)=20\cdot2^k$ is already divisible by $b(n)$" with
   the correct computation $b(n+1)10^{d}/b(n)=25\cdot10^{d-1}$ for $d\ge1$.
2. Restructure the induction to interleave the lexicographic comparison at
   each step (induction on $m$ as in §2), so that $a(7)=10$ and
   $x=10\cdot2^{k+1}$ are available from the induction hypothesis when
   used; drop or qualify the claim about arbitrary admissible sequences.
3. Either quote Barker's generating function and derive it from the closed
   form (§5), or remove the g.f. assertion from the theorem statement.
4. Minor: add the one-line distinctness argument for $b$ (§1), and note
   $5\mid6\cdot10^{d}$ in the $a(7)$ step.

With corrections 1–3, the proof is complete and correct.
