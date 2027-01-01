# Linear-form divisibilities for A295433

Hoechang Ray Kim, 2026-12-31.

Result: for $a(n)=(12n)!\,n!/((8n)!\,(3n)!\,(2n)!)$, the numbers
$6n-1$, $12n-1$, $8n+1$ divide $a(n)$,
$35a(n)/((6n-1)(12n-1)(8n+1))$ and
$95095\,a(n)/((12n-1)(12n-5)(12n-7)(12n-11))$ are integers for all
$n\ge0$, with sharp constants; see `note.md` for the full statement
and proof.

Novelty level: modest. This is an explicit instance, with sharp
constants, of the similar-results suggestion recorded in the A295431
entry for the 52 sporadic integral factorial ratios. The method is
the standard floor-sum analysis of prime exponents in factorial
ratios. No prior statement of these divisibilities for this ratio was
found in the sources checked on 2026-12-31 (the A295433, A295431,
A295432 and A347856 entries read in full; web searches for the entry
number, its initial values, the exact constants 35 and 95095 in this
context, and site searches of Zenodo, arXiv, SSRN and Left to Solve);
that is a bounded search result, not a proof of priority. Related
divisibility results for two sibling ratios are already on record
(Miguel Cerdá Bennassar, Zenodo DOI 10.5281/zenodo.24013448,
covering A295431 and A295432 only; checked 2026-12-31, it contains
no A295433 statement, no $8n+1$ form and no constant 95095), so
the general phenomenon is known.

Verification: paper proof in `note.md`; `certificate.py` independently
checks two implementations of $a(n)$, the step-function intervals,
the valuation formula against direct factorisation, the small-scale
residue claims, all statements exactly for $n\le60$, a prime-valuation
scan for $n\le5000$, and sharpness of the constants. Run:
`python3 certificate.py`.
