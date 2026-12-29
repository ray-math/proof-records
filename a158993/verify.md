# Adversarial verification — A158993

Checks performed 30 December 2026, attacking the proof in `proof.md`:

1. **Small cases.** $m=1$ works; single digit $m>1$ gives right side
   $\varphi(1)=1\ne m$. Odd $m\ge11$: each $m/d_i$ odd $>1$, so each
   $\varphi(m/d_i)$ even, sum even $\ne m$. The evenness step therefore
   covers all $m>1$ outside the enumeration, and even single digits are in
   the enumeration.
2. **Digit 5 / factor 5.** $m$ even and $5\mid m$ forces last digit $0$,
   excluded by hypothesis. Digit $5$ would force $5\mid m$. So
   $D_i\ne5$ and the denominator bound $504$ is correct; with digit $5$
   allowed the bound would be $2520$ and the radical list would grow.
3. **The $D_i$ table.** Re-derived: $S=\{q\mid m: v_q(d)=v_q(m)\}$, not
   merely $v_q(m)=1$. All digit/$S$ combinations enumerated by hand give
   $D\in\{1,2,3,4,6,7,8,9\}$; e.g. $d=6,S=\{2,3\}$ gives $D=2$,
   $d=8,S=\{2\}$ gives $D=4$, $d=9,S=\{3\}$ gives $D=6$. No $D=5$ case
   survives Step 1.
4. **Closure.** For prime $q>7$ dividing $m$, $q\nmid d_i$ so
   $q\mid m/d_i$ and $q-1\mid\varphi(m/d_i)$ for every $i$, hence
   $q-1\mid m$. This holds for every exponent $v_q(m)\ge1$.
5. **Budgets.** Denominator exponent formula rechecked, including the
   cases $3\nmid r$ (only contribution $v_3(7-1)=1$ unless closure forces
   $3\mid r$) and $7\nmid r$ (no contribution unless closure forces
   $7\mid r$). Budgets (2) in `proof.md` follow.
6. **Search completeness.** Pruning is by the monotone budgets only, not
   by the denominator condition, so no valid radical is pruned at an
   intermediate subset. Candidates $q$ are generated from divisors
   composed of current primes with exponent caps $4,3,2,1$; any valid next
   prime $q$ has $q-1$ of that form by closure and (2), and primes are
   adjoined in increasing order, which is valid because prime factors of
   $q-1$ are $<q$. Depth $\le4$ odd primes by the $v_2$ budget. Two
   implementations (exploratory script and `verify.py`) return the same
   25 radicals, matching the OEIS comment's 24 plus $r=2$.
7. **Digit bound.** $L\le9r/\varphi(r)\le9\cdot91/24=34.125$; the maximum
   $91/24$ at $r=546$ was checked over the full list. $L\le34$ gives
   $m<10^{34}$, matching the enumeration limit (strict inequality in
   code: `val < LIMIT`).
8. **Enumeration coverage.** Every valid $m$ has radical in the list, so
   it is generated in its own radical class (exponents $\ge1$ there;
   zero exponents allowed in code only add duplicates). Candidate count
   $3{,}919{,}356$ agrees between C++ and Python, and with an independent
   tuple count.
9. **Overflow.** C++ uses `unsigned __int128` (max $\approx3.4\times10^{38}$).
   Largest intermediates: recursion value times a prime $\le883$ below
   $10^{34}\cdot883<10^{37}$; $\varphi$ partial products times $(p-1)$
   below $10^{37}$; running sum below $2\times10^{34}$ due to early exit.
   Python uses exact big integers and agrees.
10. **$\varphi$ computation.** C++ computes $\varphi(m/d)$ from the
    exponent vector; Python computes $n\prod_{p\mid n}(1-1/p)$ over radical
    primes. Different formulas, same 15 values. Brute force to
    $3{,}000{,}000$ from the definition finds only $1,211896$, consistent.

No gaps found. Remaining risk is novelty only: an unindexed prior proof of
completeness may exist; the OEIS comment's heuristic statement is the
closest prior material found.
