#set page(paper:"a4",margin:2.2cm)
#set text(font:"New Computer Modern",size:11pt)
#set par(justify:true,leading:0.65em)
#show heading: set text(font:"New Computer Modern")
= Iteration of $tau(sigma(n)) sigma(tau(n))$: the seven cycles of A336687

_Hoechang Ray Kim_

== Abstract

Let $tau(n)$ be the number of divisors of $n$, $sigma(n)$ the sum of
its divisors, and $f(n)=tau(sigma(n)) sigma(tau(n))$ (OEIS A336687).
Ren conjectured that iterating $f$ from any positive integer reaches
one of seven cycles:
$(1)$, $(468)$, $(3240)$, $(2184,3528)$, $(2700,2912)$,
$(270,930,837)$, and $(896,992,1008,1152,960)$.
We prove this. Two uniform estimates,
$tau(n)^4 <= 6561 n$ and $sigma(n)^4 <= 3 n^5$, imply
$f(n)^16 <= 3^77 n^10$, hence $f(n)<n$ for all $n >= 1327566$.
The remaining finite range is checked exhaustively, by two
independent sieve implementations and by a Lean 4 formalisation
whose finite evaluations use `native_decide` (disclosed in
Section 4). The fixed-point classification ${1,468,3240}$ is Ren's
(2026), and the estimates overlap with that prior work; neither is
claimed as new here.

== 1. Statement

_Theorem._ _For every positive integer $n$, some iterate $f^k(n)$
lies in one of the seven cycles_
$ (1), quad (468), quad (3240), quad (2184,3528), quad (2700,2912),
  quad (270,930,837), quad (896,992,1008,1152,960), $
_and these are all the cycles of $f$._

Direct computation gives $f$ on each listed cycle (e.g.
$f(270)=930$, $f(930)=837$, $f(837)=270$), so it suffices to show
that every orbit reaches one of them; any further cycle would be an
orbit reaching none.

== 2. Two estimates

_Lemma 1._ _For all $n>=1$, $tau(n)^4 <= 6561 n$._

By multiplicativity,
$ tau(n)^4/n = product_(p^e || n) (e+1)^4/p^e. $
For fixed $p$ the ratio of successive costs,
$((e+2)/(e+1))^4\/p$, is decreasing in $e$, so the cost is unimodal
and its maximum is located where this ratio crosses $1$. Checking
gives maxima exceeding $1$ only at: $81\/2$ ($p=2$, $e=5$),
$256\/27$ ($p=3$, $e=3$), $81\/25$ ($p=5$, $e=2$), and $16\/p$
($p=7,11,13$, $e=1$); for $p>=17$ the cost is at most $1$ already
at $e=1$ and decreases thereafter. Hence
$ tau(n)^4/n <= (81/2)(256/27)(81/25)(16/7)(16/11)(16/13)
  = 127401984/25025 approx 5090.99 < 6561 = 9^4. $
#h(1fr) $square$

_Lemma 2._ _For all $n>=1$, $sigma(n)^4 <= 3 n^5$._

Again by multiplicativity,
$ sigma(n)^4/n^5 = product_(p^e || n) sigma(p^e)^4/p^(5e). $
Since $sigma(p^(e+1))\/sigma(p^e)
= (p^(e+2)-1)\/(p^(e+1)-1) < p$, the cost ratio between consecutive
$e$ is $< p^4\/p^5 = 1\/p <= 1\/2$; the cost decreases with $e$, so
the maximum is at $e=1$, namely $(1+p)^4\/p^5$: this is $81\/32$
for $p=2$, $256\/243$ for $p=3$, and at most $1$ for $p>=5$
($6^4=1296<3125=5^5$, and $(1+p)^4\/p^5$ decreases in $p$). Thus
$ sigma(n)^4/n^5 <= (81/32)(256/243) = 8/3 < 3. $
#h(1fr) $square$

== 3. Descent and the finite check

Composing the lemmas,
$ tau(sigma(n))^16 <= 9^16 sigma(n)^4 <= 9^16 dot 3 n^5, $
$ sigma(tau(n))^16 <= 81 tau(n)^20 <= 81 dot 9^20 n^5, $
and multiplying (note $3^5 dot 9^36 = 3^77$),
$ f(n)^16 <= 3^77 n^10. $
Therefore $f(n)<n$ whenever $n^6 > 3^77$, i.e. for all
$n >= N_0 := 1327566 = ceil(3^(77\/6))$ (integer arithmetic:
$(N_0-1)^6 <= 3^77 < N_0^6$). Every orbit strictly descends until
it enters $n <= N_0$. Moreover every cycle meets this range: the
predecessor of the largest element of a cycle cannot be $>=N_0$,
since $f$ strictly decreases there.

It remains to check $n <= N_0$. This was done exhaustively, twice,
by independent implementations: a sieve computing $tau$ and
$sigma$ directly, and a smallest-prime-factor sieve. Both agree:
every $n <= 1327566$ reaches one of the seven cycles, with basin
sizes
$ 1, quad 330170, quad 496010, quad 7314, quad 81815, quad 24170,
  quad 388086 $
(in the order of the theorem), maximum distance $14$ to a cycle
(attained at $n=246240$), and $max f(n) = 190464$ on the range.
Together with the descent, this proves the theorem. #h(1fr) $square$

== 4. Lean formalisation and disclosure

The argument is formalised in Lean 4 (`Bound.lean`, `Checker.lean`,
`Main.lean`). Lemmas 1 and 2, the bound $f(n)<n$ for $n>=N_0$, and
the soundness of a reflection checker (computing $f$ by trial
division, with a proved equation to the mathematical $f$) depend
only on the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`).

The two finite evaluations are discharged by `native_decide`:
$f(n)<n$ for $40001 <= n < 1327566$ (the values with $f(n)>=n$ are
only $447$ in number, all $<=32760$), and $f^30(n)$ in a cycle for
$1 <= n <= 40000$. Consequently the main theorem additionally
depends on the axiom `Lean.ofReduceBool`, i.e. on the correctness
of compiled-code evaluation. Kernel `decide` for the same checker
was measured at about $0.17$ seconds per value near $10^6$, about
$60$ CPU-hours for the full range, and is not feasible; this is
why `native_decide` is used, and it is disclosed rather than
hidden. The sieve computations of Section 3 are independent of
Lean and corroborate the same finite check.

== 5. Novelty note

The iteration conjecture is Ren's (OEIS A336687 comment); the
fixed-point classification ${1,468,3240}$ was proved by Ren (2026)
and is accepted in Lean at Left to Solve, whose target covers only
that classification. The estimates of Section 2 overlap with that
prior work and are not claimed as new. As of 2026-12-29 the OEIS
entry still marked the iteration statement as a conjecture,
verified up to $10^7$; no proof of it was found in OEIS, Left to
Solve, GitHub, arXiv, Zenodo, Formal Conjectures, or Palomar.
"Not found", not "proved open".

== References

[1] OEIS Foundation, sequence A336687, including Ren's comment
stating the iteration conjecture.

[2] Ren (2026), fixed-point classification for A336687; Lean proof
accepted at Left to Solve, `lefttosolve.com/p/oeis-a336687`.
