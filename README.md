# proof-records

Verified results on open math problems. Each result lives in its own
folder with a report, the full Lean formalization sources, and
reproduction instructions. New results are added as new folders and
new rows in the table below.

| Problem | Result | Date | Verification level |
|---|---|---|---|
| Erdős #1011, r=5 | Max edges of triangle-free 5-chromatic graphs: n=44 → 366, n=45 → 385 | 2026-12-24 | Lean 4 formalization, full build 2,201/2,201 modules, standard axioms only |
| [Erdős Problem #1011, r=5, n=43](erdos1011-43/) | Max edges for triangle-free graphs with chromatic number ≥5: 347; forcing threshold 348 | 2026-12-26 | Lean 4, 12,223 reachable local targets, final builds and standard-axiom audit passed; local cached verification |
| [Erdős Problem #1011, r=5, n=42](erdos1011-42/) | Max edges for triangle-free graphs with chromatic number ≥5: 329; forcing threshold 330 | 2026-12-26 | Lean 4, 12,223 reachable local targets, final builds and standard-axiom audit passed; shared cached verification |

## Layout

- erdos1011-42/ — separately developed Lean kernel proof, mathematical report, exact source package and order-specific verification receipts. Shared cache with the order-43 proof; prior computer-assisted result attributed.

- erdos1011-43/ — separately developed Lean kernel proof, mathematical report, exact source package and verification receipts. A prior computer-assisted result is attributed in the report.

- `erdos1011-44-45/` — report (`report.md`), Lean sources
  (`ProofLab/`, `vendor/`), certificate scripts (`scripts/`),
  `lakefile.toml`, `lean-toolchain`, reproduction README.

## License

Code and reports in this repository are MIT licensed (see `LICENSE`),
except vendored third-party sources, which keep their original licenses.
In particular, `erdos1011-44-45/vendor/erdos1011/` (Agrawal's Erdős #1011
infrastructure) is Apache-2.0; see the `LICENSE` and `NOTICE` files there.
