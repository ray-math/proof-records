# A086552: smallest predecessor need not be prime

Hoechang Ray Kim, 2027-01-01.

Result: Part (2) of the two-part conjecture in OEIS A086552 is false, even after discarding the trivial edge case \(n=2\). For \(n=17\), the least \(x\ge 2\) with \(\tau(x)/\tau(x-1)=17\) is \(x=983040\), but \(x-1=983039=241\cdot 4079\) is composite.

Novelty level: No proof or disproof of part (2) was found in the sources checked on 2027-01-01; this is not a guarantee of priority. Part (1) is not addressed here.

Verification method: Exact factorizations give \(\tau(983040)=68\) and \(\tau(983039)=4\). Minimality is certified by `certificate.py`, which computes \(\tau\) on the full range \(1\le m\le 983040\) by two independent methods (counting by multiples and prime-exponent factorization), checks that the tables agree, and checks that \(x=983040\) is the only \(x\) in \(2\le x\le 983040\) with \(\tau(x)=17\tau(x-1)\). The script uses only the Python standard library and prints `PASS`.
