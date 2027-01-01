# Arbitrarily long extremal abelian-square-free words over four letters

Hoechang Ray Kim · 1 January 2027

**Result.** There are infinitely many extremal abelian-square-free words
over a four-letter alphabet, proving Conjecture 4.2 of Ter-Saakov and
Zhang (arXiv:2009.10186). Explicitly, with Keränen's 85-letter morphism
$\varphi$ and fixed caps
$L=\texttt{dcdacdbcbacbcdacabadb}$,
$R=\texttt{bcdbdabcdacabcadbcbdbca}$,
the words $W_m=L\varphi^m(a)R$ ($m\ge2$) are abelian-square-free, and
inserting any letter at any position creates an abelian square.

**Novelty level.** No prior proof of the linear statement was found
(places checked are listed in `novelty.md`). A 2026 Zenodo record claims
the circular analogue via insertion rigidity; it does not certify the
end insertions of a linearization. The internal rigidity used here is
re-verified independently in `verify.py`; the new parts are the boundary
caps and the automaton exclusion of junction-crossing squares.

**Verification.** Human proof in `proof.md`; finite checks and the
crossing automaton are certified by `verify.py`
(`python3 verify.py` prints `ALL CHECKS PASSED`). No Lean formalization.
External peer review pending.
