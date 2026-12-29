# Erdős #1011 (r=5): exact maximum edges for n=44 and n=45

Hoechang Ray Kim, 2026-12-24.

Triangle-free graphs that need five colours, on 44 and 45 vertices,
have at most 366 and 385 edges respectively, and both bounds are
sharp. See `report.md` for the full report, novelty disclosure
(n=46 was recorded earlier by Nicolas Fernando Martini; no priority
is claimed for it), and honest limits.

## Reproduce

Lean 4.37.1 (`lean-toolchain`), Mathlib v4.37.1.

```bash
lake exe cache get
lake build ProofModules
python3 scripts/erdos1011/build_closure_parallel.py Erdos1011Hard44 4 12 farkas44-build.log
```

The dependency closure is 2,201 modules; a full build takes hours
(heavy modules take minutes each). Finished modules are skipped on
rerun. Axiom check: `#print axioms` at the end of
`ProofLab/Erdos1011Branches4544.lean` and
`ProofLab/Erdos1011Hard44.lean` should list only
`propext, Classical.choice, Quot.sound`.

## License

MIT (see the repository root `LICENSE`), except `vendor/erdos1011/`,
which is Apache-2.0 with its own `LICENSE` and `NOTICE`.
