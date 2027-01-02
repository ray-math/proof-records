# Liang–Wu path-isolation conjecture holds at k = 9

Hoechang Ray Kim, 2027-01-02.

For a graph $G$, the $P_k$-isolation number $\iota(G,P_k)$ is the minimum
size of a set $S\subseteq V(G)$ such that $G-N[S]$ contains no path on
$k$ vertices. Liang and Wu proved that every connected graph $G$ with
$m$ edges, $G\not\cong C_{k+3}$, satisfies $\iota(G,P_k)\le 2m/(k+4)$ for
$k\in\{5,6,7\}$ and conjectured the same bound for every $k\ge 8$.
The case $k=8$ was settled by Shreif (arXiv:2612.48394, 2026-12-30);
counterexamples for $k\ge 25$ are recorded in the companion records
[`liang-wu-k25`](../liang-wu-k25/README.md) and
[`liang-wu-k24`](../liang-wu-k24/README.md) (the latter refutes $k=24$).

**Result.** The conjecture holds at $k=9$: every connected graph $G$
with $m$ edges and $G\not\cong C_{12}$ satisfies
$\iota(G,P_9)\le 2m/13$.

The proof (see [`note.md`](note.md)) is a simultaneous induction on $m$.
For $m\not\equiv 6\pmod{13}$ it adapts Shreif's $k=8$ argument by an
integrality trick: the induction loses exactly $1/13$, which integrality
of $\iota$ absorbs except in the residue class $m\equiv 6\pmod{13}$.
That class, and the auxiliary statement that there are no "tight"
graphs with $m=13t$, $t\ge 2$, $\iota=2t$ and no extremal graphs with
$m=13a+7$, $\iota=2a+1$, $a\ge 1$, are proved together. The extremal
case is reduced to a single configuration (a branch gadget attached to
an extremal graph with $m=13a+1$), then to a cascade decomposition into
gadgets and base pieces (path/cycle caterpillars, defect pieces with
two leaves at an endpoint, and triangle-cap pieces with arbitrarily
long tails, classified in note §7), and finally to a charging
argument on a maximal feasible packing plus a finite analysis of the
remaining all-"bad-alone" case.

**Novelty.** As of 2027-01-02, no proof or counterexample for $k=9$ was
found in arXiv, Zenodo, Left to Solve, isitsolved, or web searches by the
exact statement, the bound $2m/13$, and the $P_9$-isolation terminology;
the latest related record found was Shreif's $k=8$ paper. Novelty is
stated at the level "no prior result found", not as a priority claim over
unindexed records. (The Left to Solve entry page for this problem could
not be located directly, so that check is search-level only.)

**Verification.** Paper proof with computational certificates; no Lean
formalization. Several finite steps are exhaustive enumerations checked
by the scripts in [`certificates/`](certificates/), each described with
its exact scope and run command in `note.md` §10. The largest are: a
finite branch-type enumeration (685,281 configurations), an $m=14$
extremal-graph enumeration depending on nauty `geng` (450,141 connected
graphs, 12 extremal, 242,830 gadget attachments with explicit witnesses),
and a charging-lemma check over all $46{,}108$ canonical base-piece
shapes with $m\le20$ (defect and triangle-cap pieces included, $0$
failures), with the token model itself validated against exact
longest-path and brute-force computations. An earlier draft's
charging check omitted the defect/cap pieces and mishandled the
$m=1$ piece; note §7–§9 are the repaired version (classification
from $r_P\le5$, arc bound reproved, $m=1$ special feasibility rule,
$\delta$ classification rechecked). The proof was assembled from
separately audited pieces and has not had independent human peer
review; the remaining dependencies are the enumeration modelling
(§5 pattern orbits, the §8 token model and its stub facts), the
`geng` enumeration, and the cascade/tight-classification facts
listed in note §10 — those are the main places a reader should
check first.
