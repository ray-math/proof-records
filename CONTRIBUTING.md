# Record format

Each result lives in its own top-level folder (for example `a250030/`)
and is listed in the index table in the root `README.md`.

A record folder contains:

- `README.md` — title, byline (`Hoechang Ray Kim, YYYY-MM-DD.`), statement of the result, novelty level
  (which sources were checked and what was not found), verification
  method and its limits, and a list of the files in the folder.
- `note.md` (or `proof.md`) — the full paper proof.
- Certificate files as needed: computation scripts (Python/C++),
  Lean sources, and their outputs or verification records.

Rules:

- Every record folder carries the byline `Hoechang Ray Kim, YYYY-MM-DD.` under its title.
- No personal names other than the repository owner's in record
  titles, bylines, or index entries. Prior work is credited by
  citation as usual.
- State scope exactly: what is proved, what is prior work, and what
  remains open or unverified. "No proof found" is not a priority claim.
- Add a row to the root index table when a record is added, so no
  folder is left unindexed.
