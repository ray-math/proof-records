# No composite simultaneous jump of length 8 in the squarefree or low-multiplicity cases

Hoechang Ray Kim, 2027-01-02.

Result: There are no composite integers \(n\) and \(n+8\) satisfying
\(\varphi(n+8)=\varphi(n)+8\) and \(\sigma(n+8)=\sigma(n)+8\) if either both
numbers are squarefree, or both have at most three prime factors counted with
multiplicity.

Novelty level: restricted extension of the simultaneous-jump problem recorded
for jump length \(12\) in OEIS A056777; no proof found in sources checked on
2027-01-02.

Verification method: complete elementary paper proof in `note.md`, plus the
self-contained Python certificate in `certificate.py`, which sieves to
\(10^6\), checks the pattern formulas and algebra identities, and prints
`PASS` with the key counts.
