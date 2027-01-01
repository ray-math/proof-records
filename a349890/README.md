# A349890 triangle is a permutation of the positive integers

Hoechang Ray Kim, 2027-01-01.

Result: For \(e(n)=1+\lfloor\log_2 n\rfloor\) and \(1\le k\le n\), the triangle
\(T(n,k)=n2^{e(n)}-(4^{e(n)}-1)/3-k(k-1)/2\) contains every positive integer
exactly once; the associated recurrence stated in the entry is also proved.

Novelty level: No proof was found in the sources checked on 2027-01-01. This is
not a guarantee of priority.

Verification method: A complete elementary paper proof in `note.md`, plus
finite independent cross-checks in `certificate.py` using only the Python
standard library.
