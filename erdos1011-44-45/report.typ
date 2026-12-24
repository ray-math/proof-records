#set page(paper: "a4", margin: (x: 2.6cm, y: 2.8cm),
  numbering: "1", number-align: center)
#set text(font: ("New Computer Modern", "Latin Modern Roman"), size: 11pt)
#set par(justify: true, leading: 0.72em, spacing: 1.1em)
#set heading(numbering: "1.")
#show heading.where(level: 1): it => block(above: 1.6em, below: 0.9em)[
  #set text(size: 13pt, weight: "bold")
  #it
]
#show heading.where(level: 2): it => block(above: 1.3em, below: 0.7em)[
  #set text(size: 11.5pt, weight: "bold")
  #it
]

#let theorem(title, body) = block(above: 1.2em, below: 1.2em)[
  #text(weight: "bold")[#title] #emph(body)
]

#align(center)[
  #text(size: 17pt, weight: "bold")[
    Triangle-Free Graphs of Orders 44 and 45 with\
    Chromatic Number at Least 5: Exact Maximum Edges\
    (Erdős Problem \#1011)
  ]
  #v(1.4em)
  #text(size: 12pt)[Heochang Kim]
  #v(0.5em)
  #text(size: 11pt)[24 December 2026]
]

#v(1.2em)
#block(inset: (x: 1.2cm))[
  #set text(size: 10pt)
  #par(justify: true)[
    *Abstract.* Let $M_5(n)$ denote the maximum number of edges in a
    triangle-free graph on $n$ vertices with chromatic number at
    least $5$. Equivalently, $M_5(n)+1$ is the smallest number of
    edges that forces a triangle in an $n$-vertex graph with
    chromatic number at least $5$, in the sense of Erdős Problem
    \#1011 with $r = 5$. We determine the exact values at orders $44$
    and $45$, namely $M_5(44) = 366$ and $M_5(45) = 385$;
    i.e. the thresholds are $367$ and $386$, agreeing with the formula
    $floor((n-6)^2\/4) + 5$ known for $n >= 47$. The lower-bound
    construction is due to Agrawal; the contribution of this note is
    the upper bound. The proof reuses Agrawal's reduction to a
    residual graph of order $s in {8, 9, 10}$ and closes the remaining
    numerical gap with coupled pricing certificates (order $45$) and
    a coverage-and-slack refinement of the pricing argument (order
    $44$). Both upper bounds are formalized in Lean 4 and checked by
    the Lean kernel; the two final theorems depend only on the
    standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
    The complete source, together with records of four independent
    reviews, is publicly available.
  ]
  #v(0.6em)
  *Keywords:* Erdős Problem \#1011; triangle-free graph; chromatic
  number; extremal graph theory; Lean 4; formal verification.
  #v(0.4em)
  *Data and code:*
  #link("https://github.com/ray-math/proof-records/tree/main/erdos1011-44-45")
  #v(0.4em)
  *DOI:* 10.5281/zenodo.25587089 (reserved)
]

= Introduction

Erdős Problem \#1011 asks, for fixed $r$ and $n$, for the smallest
number of edges in an $n$-vertex graph with chromatic number at least
$r$ that forces a triangle. We write $M_r(n)$ for one less than this
threshold: the maximum number of edges in a triangle-free $n$-vertex
graph with chromatic number at least $r$. This note concerns the case
$r = 5$.

The extremal number is governed, for all sufficiently large $n$, by a
blow-up of the Mycielski graph $M_5$ (23 vertices, 71 edges): blowing
up the edge $(21, 22)$ into a pair of independent sets yields, for
$n >= 27$, a triangle-free graph with chromatic number at least $5$
and exactly $floor((n-6)^2\/4) + 5$ edges. This construction, already
present in Agrawal's formalization, shows that
$M_5(n) >= floor((n-6)^2\/4) + 5$ for $n >= 27$, and the question is
for which $n$ this bound is tight.

Prior to the present work, the known values were as follows.
Goedgebeur's enumeration determined $M_5(22) = 72$, $M_5(23) = 80$, and
$M_5(24) = 88$ [4]; for $n <= 21$ no triangle-free $5$-chromatic
graph exists (Jensen–Royle). At the other end, Kitamura proved in
Lean that the formula is exact for $n >= 80$, and Agrawal extended the
exact range to $n >= 47$ [2, 3]. The intermediate orders
$25 <= n <= 46$ remained open; indeed the formula is false at
$n = 25, 26, 27$, where edge blow-ups of the 22-vertex extremal graph
give $M_5(25) >= 97$, $M_5(26) >= 106$, and $M_5(27) >= 116$, against
the formula values $95$, $105$, and $115$.

For $n = 46$ we are not first. Nicolas Fernando Martini submitted a
result to Erdős Problem a Day on 20 December 2026 (reviewed
21 December 2026) and registered it with Palomar as
PALOMAR-2026-12-23-000135 (mechanically verified 23 December 2026)
[5]. That record gives a sharpness witness at $n = 46$ and the
conditional exact value, assuming the $n = 47$ theorem. We claim no
priority for $n = 46$. As of that registration, the range
$25 <= n <= 45$ was still recorded as open: "The orders 25 to 45 for
$r = 5$ remain open."

The present note settles the two largest of those orders.

#align(center)[
  #table(
    columns: (auto, auto, auto),
    align: (center, center, left),
    stroke: (x, y) => if y == 0 { (top: 0.8pt, bottom: 0.5pt) }
      else if y == 8 { (bottom: 0.8pt) } else { none },
    inset: (x: 8pt, y: 4.5pt),
    table.header([*$n$*], [*$M_5(n)$*], [*Status*]),
    [22, 23, 24], [72, 80, 88], [Goedgebeur (enumeration)],
    [25–39], [—], [open (formula false at 25, 26, 27)],
    [40], [294 (claimed)],
      [module build complete; theorem assembly incomplete],
    [41, 42, 43], [311, 329, 347 (claimed)],
      [computational-certificate level; Lean incomplete],
    [*44*], [*366*], [*this note; verified in Lean*],
    [*45*], [*385*], [*this note; verified in Lean*],
    [46], [405 (conditional)], [Martini (prior public record)],
    [$>= 47$], [$floor((n-6)^2\/4) + 5$],
      [Kitamura ($n >= 80$), Agrawal ($n >= 47$)],
  )
]

A novelty recheck on 24 December 2026 — the Erdős Problem a Day
submission list, the Palomar registry (math.CO), erdosproblems.ai, and
general web search — found no public claim settling $n = 44$ or
$n = 45$ other than Martini's $n = 46$ record. Absence from search is
not a complete guarantee, and the search should be repeated
immediately before any further external publication.

= Result

#theorem("Theorem 1.")[
  $M_5(44) = 366$ and $M_5(45) = 385$. Equivalently, the Erdős
  \#1011 thresholds at $r = 5$ are $367$ for $n = 44$ and $386$ for
  $n = 45$, namely $floor((n-6)^2\/4) + 6$ in both cases.
]

The theorem is formalized in Lean 4 using the `thresholds` definition
of the Formal Conjectures project verbatim [6]:

#block(inset: (x: 1cm))[
  #set text(font: ("DejaVu Sans Mono",), size: 9.5pt)
  ```lean
  theorem erdos1011_exact_45 :
      IsLeast (Erdos1011.thresholds 5 45) ((45 - 6) ^ 2 / 4 + 6)

  theorem erdos1011_exact_44 :
      IsLeast (Erdos1011.thresholds 5 44) ((44 - 6) ^ 2 / 4 + 6)
  ```
]

Both statements are unconditional. `IsLeast` packages the two
directions: sharpness, i.e. a triangle-free graph with chromatic
number at least $5$ and one edge fewer than the threshold, and the
upper bound, i.e. every graph at or above the threshold with
chromatic number at least $5$ contains a triangle. Sharpness is
Agrawal's blow-up construction described above and is not our
contribution. The content of this note is the upper bounds
$M_5(44) <= 366$ and $M_5(45) <= 385$.

= Proof outline

== Agrawal's reduction

The skeleton of the argument is Agrawal's proof for $n >= 47$ [3],
whose infrastructure is vendored in the accompanying repository
(`vendor/erdos1011/`, Apache-2.0, with attribution). The key
observation is that the hypothesis $n >= 47$ enters that proof only
in the final numerical inequality, not in the structural steps.

Let $H$ be a hypothetical counterexample: a triangle-free graph on
$n in {44, 45}$ vertices with chromatic number at least $5$ and more
edges than the formula value. Take an edge $u v$ of maximum degree
sum, and let $R$ be the residual graph induced by the vertices
adjacent to neither $u$ nor $v$, of order $s = |R|$. The remaining
vertices split into two sides according to adjacency to $u$ and $v$;
let $cal(A)$ and $cal(B)$ be the families of $R$-neighborhood
patterns (supports) occurring on the two sides. A counting argument
gives
$ e(H) <= floor((n-s)^2\/4) + e(R) + "surplus"(cal(A), cal(B)), $
where
$"surplus"(cal(A), cal(B)) = sum_(I in cal(A)) |I|
  + sum_(J in cal(B)) |J| - \# { "crossing pairs" (I, J) }$.
Hence the formula follows once
$e(R) + "surplus"(cal(A), cal(B)) <= A(n, s)$, where the allowance
is $A(n, s) := floor((n-6)^2\/4) - floor((n-s)^2\/4) + 5$.

Most values of $s$ are already excluded. The case $s <= 5$
contradicts the chromatic-number hypothesis; $s = 6$ is closed for
all $n$ by the classification of $R$; $s >= 11$ is excluded for
$n <= 46$ by a degree-averaging argument; and $s = 7$ is closed by
Agrawal's coupled bound $e(R) + "surplus" <= 21$. The new work is
therefore the three cases $s = 8, 9, 10$, with allowances:

#align(center)[
  #table(
    columns: 4,
    align: center,
    stroke: (x, y) => if y == 0 { (top: 0.8pt, bottom: 0.5pt) }
      else if y == 2 { (bottom: 0.8pt) } else { none },
    inset: (x: 8pt, y: 4.5pt),
    table.header([*$n$*], [*$A(n,8)$*], [*$A(n,9)$*], [*$A(n,10)$*]),
    [45], [43], [61], [79],
    [44], [42], [60], [77],
  )
]

The residual graph $R$ is triangle-free and non-bipartite, so it
contains an odd cycle of length $ell in {5, 7, 9}$. The case
analysis splits further according to the independence number
$alpha(R)$ and the edge count $e(R)$, using a pentagon bound, the
outer bipartition of the odd cycle, and enumeration of labeled models
of $R$ up to isomorphism-orbit representatives.

== Coupled pricing certificates

The surplus is bounded by Agrawal's pricing lemma. Given a family
$cal(U) supset.eq cal(A), cal(B)$ of independent sets of $R$ and
integer prices $(a, b)$, one computes a row value
$"value"(cal(U), R, J, a, b)$ for each $J in cal(B)$; if every row
value is below $2(q+1)$, then
$"surplus"(cal(A), cal(B)) <= q$. In the $n >= 47$ proof, $cal(U)$
is a universe determined by the cycle type alone, and $e(R)$ and the
surplus are maximized separately. We tighten the argument in two
ways.

First, the bound is *coupled*: $cal(U)$ is taken to be the family of
independent sets of the actual residual graph $R$. The denser $R$
is, the smaller $cal(U)$ becomes and the lower the pricing bound
drops, so the loss from maximizing $e(R)$ and the surplus separately
disappears. In the dense branches the labeled models of $R$ are
enumerated, reduced to orbit representatives, and the pricing check
is performed for each model. Second, the integer prices $(a, b)$ are
optimized row by row, rather than taken from a fixed binomial price
table. These two improvements close the case $n = 45$ in all three
branches $s = 8, 9, 10$.

== Coverage and slack at order 44

Order $44$ requires one further idea, extracted from the internal
structure of the pricing lemma's proof. For a minimal representing
family $cal(P)$ dominating $cal(B)$, one has
$"surplus" <= "weight"(cal(P)) - "slack"(cal(P), cal(B))$,
and $"weight"(cal(P))$ is bounded by the row value of the tight
union. Since $H$ may be taken edge-maximal triangle-free, *coverage*
holds: every residual vertex lies in some $cal(B)$-support. If the
tight union is not all of $R$, coverage forces $"slack" >= 1$, so
non-full rows need only be checked against a criterion relaxed by
one step. The worst rows are all non-full, and consequently every
general branch bound drops by $1$, which is exactly the margin
needed at $n = 44$. Three subcases of the $s = 10$ branch survive
this argument — $ell = 7$ with no outer edges and $e(R) = 19$;
$ell = 5$ with no outer edges and $e(R) = 15$; and $ell = 5$ with
cap at most $5$ and $e(R) = 20$ — and are discharged separately in
`ProofLab/Erdos1011Hard44.lean`.

Tools needed at smaller orders — the rainbow condition coming from
$chi >= 5$, parity refinements, exact rainbow covers, and structured
mixed-integer programming with Farkas certificates — play no role at
$n = 44, 45$. Detailed per-branch numerics and records of failed
approaches are kept in the working notes accompanying the source.

= Formal verification

Both upper bounds are formalized in Lean 4.37.1 with Mathlib
v4.37.1. The full dependency closure of the final theorem
`erdos1011_exact_44` comprises 2,201 modules; it was built to
completion on a single machine on 24 December 2026 (2,201/2,201, no
failures). The pricing row checks and model enumerations enter as
finite checks inside generated Lean modules, discharged by
`decide +kernel`, i.e. rechecked directly by the Lean kernel; no
external solver needs to be trusted, and no compiler-trust axiom is
introduced.

An axiom audit gives, for both final theorems, dependence only on
the standard three axioms:

#block(inset: (x: 1cm))[
  #set text(font: ("DejaVu Sans Mono",), size: 9pt)
  ```
  'erdos1011_exact_45' depends on axioms:
      [propext, Classical.choice, Quot.sound]
  'erdos1011_exact_44' depends on axioms:
      [propext, Classical.choice, Quot.sound]
  ```
]

In particular there is no `sorryAx`. The sources contain no use of
`sorry`, `admit`, or `native_decide`, and no new `axiom` declarations
(mentions of the words in comments and strings excepted), as
reproduced by the grep checks in the independent reviews below.

One caveat should be stated plainly. The axiom output above was
obtained from a cloud build in which 1,736 batch modules had been
replaced by empty stubs; checking the batch modules themselves is
the job of the single-machine full build. There is therefore as yet
no single record that obtains the full build and the axiom output
together on one machine, and the axiom output has not been
independently reproduced (see §5). The author's records are kept,
clearly distinguished, in `axioms.txt` in the repository.

The result can be reproduced from the public repository as follows.
A full build takes on the order of hours (seconds to tens of minutes
per module); already-built modules are skipped, so rerunning after
an interruption resumes.

#block(inset: (x: 1cm))[
  #set text(font: ("DejaVu Sans Mono",), size: 9.5pt)
  ```bash
  lake exe cache get
  lake build ProofModules
  python3 scripts/erdos1011/build_closure_parallel.py \
      Erdos1011Hard44 4 12 farkas44-build.log
  ```
]

The axiom check is the `#print axioms` output at the ends of
`ProofLab/Erdos1011Branches4544.lean` and
`ProofLab/Erdos1011Hard44.lean`. The underlying numerics can be
reproduced independently of Lean by `scripts/erdos1011/pricing45.py`
(about two minutes) and `scripts/erdos1011/pricing44.py` (about
fifty seconds); the lower-bound construction is checked by
`scripts/erdos1011/constructions.py`.

= Independent review

Four independent reviews were commissioned from two different agent
systems (Claude Code and OpenAI Codex), in two rounds; the full
records are in the repository (`review-result-1.md` through
`review-result-4.md`).

In the first round, both reviewers found the theorem statements and
the threshold conversion ($367/386$ versus $366/385$) correct, but
both returned a verdict of "hold publication": the dependency
sources were not yet in the repository, so third-party verification
was impossible, and access to external novelty sites was limited.
The missing sources — the full 2,201-module closure, the vendor
tree, and the scripts — were then uploaded to the public repository.

In the second round, both reviewers confirmed that the dependency
sources are complete with no missing modules, that the grep for
`sorry`/`admit`/`native_decide`/new `axiom` passes, and (review 3)
that the `thresholds` definition matches Formal Conjectures
character for character. Neither could independently execute
`#print axioms`, as that requires a full build. The disclosure at
the present stage is therefore: the axiom output is the author's
record and has not been independently reproduced. On novelty, all
reviews are at the level of "no record found in search," which is
not proof that no prior record exists.

= Limitations and the open range

The claims of this note are exactly Theorem 1 and nothing more. The
values $M_5(40) = 294$ and $M_5(41) = 311$, $M_5(42) = 329$,
$M_5(43) = 347$ are at present supported only at the levels shown in
the table of §1 — a completed module build without theorem assembly
at $n = 40$, and computational certificates without complete Lean
formalization at $n = 41, 42, 43$ — and must not be cited as
established theorems. The range $25 <= n <= 39$ remains open, and
the formula itself fails at $n = 25, 26, 27$, so the remaining
interval will require additional structure beyond the method used
here.

Two further limitations concern the record rather than the
mathematics. The continuous-integration workflow in the working
repository runs but currently fails at a source-checking step (the
two final files are not imported from the library root and sit
outside its namespace); CI is therefore not verifying this proof.
And the novelty claim rests on the search of 24 December 2026
described in §1.

#v(1em)
#text(size: 13pt, weight: "bold")[References]
#v(0.4em)
#set par(first-line-indent: 0pt, hanging-indent: 1.2em, spacing: 0.7em)

[1] Erdős Problem \#1011. https://www.erdosproblems.com/1011

[2] K. Kitamura, Lean proofs for $r = 4$ and for $r = 5$, $n >= 80$.
https://github.com/KitaKen1/erdos-1011-lean

[3] P. Agrawal, extension to $n >= 47$. Palomar
PALOMAR-2026-11-28-000008.
https://github.com/prabhavag/erdos-1011-five-colour

[4] J. Goedgebeur, enumeration of $(5, n)$-graphs. #emph[Journal of
Graph Theory] 93 (2020), 34–48. arXiv:1707.07581.

[5] N. F. Martini, order-46 record. Palomar
PALOMAR-2026-12-23-000135; Erdős Problem a Day submission,
20 December 2026. https://www.erdosproblemaday.com/submission/st3vwc

[6] Formal Conjectures, Erdős Problem \#1011.
https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/1011/

[7] Source code, build scripts, axiom records, and independent
review records for this note.
https://github.com/ray-math/proof-records/tree/main/erdos1011-44-45
