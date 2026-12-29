# Ren's iteration conjecture for OEIS A336687

Hoechang Ray Kim, 2026-12-29.

## Statement

Let f(n) = τ(σ(n))·σ(τ(n)). Ren conjectured (OEIS A336687 comment) that
iterating f from any positive integer reaches one of seven cycles:
(1), (468), (3240), (2184, 3528), (2700, 2912), (270, 930, 837),
(896, 992, 1008, 1152, 960).

## Proof outline

Two uniform bounds, proved by prime-power cost analysis:
τ(n)^4 ≤ 9^4·n and σ(n)^4 ≤ 3·n^5. Composing gives f(n)^16 ≤ 3^77·n^10,
so f(n) < n for n ≥ 1,327,566. Iteration therefore descends into the finite
range, which is checked exhaustively: every n ≤ 1,327,566 reaches one of
the seven cycles (maximum distance 14). The finite check was run with two
independent implementations and a Lean reflection checker.

## Files

- `paper.typ` — Typst source of the note (3 pages).
- `lean/Bound.lean`, `lean/Checker.lean`, `lean/Main.lean` — Lean 4
  formalization. The bounds and the checker soundness depend only on the
  standard axioms. **The finite check in `Main.lean` uses `native_decide`**,
  so the main theorem additionally depends on the `Lean.ofReduceBool`
  axioms, i.e. it trusts compiled-code execution. A kernel-only check was
  estimated at roughly 60 CPU-hours and was not run.

## Novelty and prior work

The fixed-point classification {1, 468, 3240} is Ren's (2026), accepted in
Lean at Left to Solve, and is not claimed here; the bound estimates also
overlap Ren's work and are cited as such. As of 2026-12-29 we could not
find a proof of the iteration conjecture in OEIS comments, Left to Solve,
GitHub, arXiv or Zenodo; "not found" is not a claim that none exists.
