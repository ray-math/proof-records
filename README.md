# proof-records

Verified results on open math problems. Each result lives in its own
folder with a report, the full Lean formalization sources, and
reproduction instructions. New results are added as new folders and
new rows in the table below.

| Problem | Result | Date | Verification level |
|---|---|---|---|
| Erdős #1011, r=5 | Max edges of triangle-free 5-chromatic graphs: n=44 → 366, n=45 → 385 | 2026-12-24 | Lean 4 formalization, full build 2,201/2,201 modules, standard axioms only |

## Layout

- `erdos1011-44-45/` — report (`report.md`), Lean sources
  (`ProofLab/`, `vendor/`), certificate scripts (`scripts/`),
  `lakefile.toml`, `lean-toolchain`, reproduction README.

## License

Code and reports in this repository are MIT licensed (see `LICENSE`),
except vendored third-party sources, which keep their original licenses.
In particular, `erdos1011-44-45/vendor/erdos1011/` (Agrawal's Erdős #1011
infrastructure) is Apache-2.0; see the `LICENSE` and `NOTICE` files there.
