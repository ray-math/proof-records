# A158993: completeness of the list

Author: Hoechang Ray Kim
Date: 30 December 2026

**Result.** The zeroless numbers $m$ with decimal digits $d_1,\dots,d_L$
(all nonzero, each dividing $m$) satisfying
$m=\varphi(m/d_1)+\cdots+\varphi(m/d_L)$ are exactly the 15 known terms of
OEIS A158993, the largest being $423732883488768$.

**Novelty level.** "No proof of completeness found" in the sources checked
on 30 December 2026 (see `novelty.md`). The OEIS comment by Max Alekseyev
(7 July 2026) already gives the radical restriction to 24 values and a
search below $10^{40}$, with finiteness stated heuristically; this record
closes the gap with a digit bound $L\le34$ and a reproduced exhaustive
enumeration. No priority claim beyond that is made.

**Verification.** Human argument plus computational certificate: radical
search and enumeration of $3{,}919{,}356$ candidates in exact arithmetic
(`enumerate.cpp`), independently reimplemented in `verify.py` with the same
outcome, plus a brute-force check up to $3{,}000{,}000$. Not a Lean
formalization. See `proof.md` for the argument and `verify.md` for the
adversarial checks.

## Files

- `proof.md` — full proof
- `novelty.md` — novelty check record
- `verify.md` — adversarial verification notes
- `enumerate.cpp` — enumeration certificate (C++)
- `verify.py` — independent reimplementation (Python)
- `results_cpp.txt` — output of `enumerate.cpp`
