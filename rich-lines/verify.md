# Verification record

1 Jan 2027

This file records exactly what was checked, by what means, and what was not checked. The proof has **not** had human refereeing; the reviews below were by AI reviewers given the note and the code. Nothing here should be read as a Lean verification of the full theorem.

## Lean scope (separate records, not in this folder)

Lean verification exists only for: $n=32$; every even $n\le200$; and $T_n(n^2)\ge3.01n$ for all sufficiently large $n$, with no explicit threshold and by a different argument from §3 of [proof.md](proof.md). There is no Lean proof of $3n+4$ lines for every even $n\ge6$. The even $n$ in between rest on the hand proof and the integer computation in this folder. The cases $n=6,8,10,12$ are covered by the even-$n\le200$ Lean check (rational-coordinate placements), not by the code here.

## Mathematics review (§§2–4 of the proof)

An adversarial review re-derived §§2–4 from the statement. It found no fatal error; the constants and the direction of every inequality checked out. Five exposition gaps were found, and all five are fixed in [proof.md](proof.md):

1. "Primitive sublattice" now explicitly says **saturated** ($\Lambda=\Gamma\cap\operatorname{span}\Lambda$), so $\Lambda$ is determined by its plane (§2).
2. The lift parameter is written as a homomorphism $\varphi:M\to\mathbb R/\mathbb Z$ with $s(m)=\varphi(m)$; the $t\cdot m$ form is stated only with $m$ in **integer coordinates** relative to a basis of $M$ (§3(c)).
3. Independence of the $s(m)$ is stated as **pairwise** independence only, with the $m_3=m_1+m_2$ obstruction noted; the variance computation in §4 uses pairwise uncorrelatedness, which is all that holds and all that is needed (§§3(c), 4).
4. The approximation step in §3(d) now includes the convergence of the right-hand side, $\mathbb E\sum g_j^2\to\mathbb E\sum g^2$, from the $L^2$ convergence of $\psi_j$ (§3(d)).
5. The factor $\frac12$ in $\mathbb E|S|$ is explained: the Palm formula sums over all primitive $v$, while $L$ identifies $\pm v$, which is why $2\pi\rho^2$ appears instead of $4\pi\rho^2$ (§4).

Also fixed from the same review's minor remarks: decile-boundary values of $\theta$ are a null set, $y/r$ is read as $0$ when $r\le1$, and using (c) when $\Phi$ depends on the random choice $S$ is done by conditioning on $\Gamma$ first.

Checked in that review: the projective-to-affine reduction and the counting of $C$; the Siegel and Rogers constants and $\mathrm{Var}\,K=\mathbb E K$; the Palm decomposition and pairwise independence; formula (1); the factor $2$ in §3(d); §3(e); the mean and variance of $c(v)$; the $\mathbb E|S|$ integral; the constants in (2) and its monotonicity in $n$; and the corollary, conditional on the §5 numerics. The reviewer's own confidence estimate was about 98% for §§2–4 and about 93% for the whole theorem including the then-unreviewed §§5–6; that is an opinion, not a verification.

## Computation review (§§5–6 and the code)

The reviewer obtained the code and data, ran them in the original repository layout, and compared against §§5–6. The mean-value formulas of §§2–4 were outside that review's scope; only their transcription into code, and the direction of every bound, were checked there.

Rerun in full:

- **`mean`**: output `n=20000 kappa=151/50: 0.97117 + 0.02555 + 0.00175 = 0.99847 n^2` and `kappa=61/20, n→∞: 0.99704 n^2`, matching §5. Re-summing the integer rows in rationals independently gave chosen points $0.9711661956$, filling points $0.0255541148$, points on added lines $0.0017516093$, **total $0.9984719197<1$** (margin $0.00153$), and the $\kappa=3.05$ limit $0.9970358661$. The assertions compare rationals, so display rounding does not inflate the claim.
- **`small`**: all $37$ values (even $14$–$80$, and $132,134,136$) passed; e.g. $n=32$ with $1024$ points and $100$ lines, $n=136$ with $18496$ points and $414$ lines, every line carrying at least $n$ points.

After copying into this folder's layout (with only path references changed in the code), `small` and `mean` were rerun once more from this directory on 1 Jan 2027 and passed with the same output (`0.99847` at $n=20000$, `0.99704` in the $\kappa=3.05$ limit). The `shell` part was not run on that occasion either.

Sampled, not rerun in full:

- **`shell`**: the samples $(\mathrm{lo},R,n)=(6,29,82)$, $(11,42,138\text{–}142)$, $(40,167,1052\text{–}1102)$, $(126,504,5472)$, $(203,815,11212)$, $(299,1195,20000)$ all passed, with max $S/n^2$ between $0.9835$ and $0.9912$. The first three were also run through the independently written `shell_014_review.cpp`, with matching $K$ and totals still below $1$ ($0.98885$, $0.99249$, $0.98524$; its different selection rule gives slightly larger $S$). **The full shell computation over all $101$ shells was not rerun.** Separately, the union of the shell intervals in `all-even.json` was checked to be exactly the even $82\le n\le20000$ with $132,134,136$ removed.

Further checks in that review:

- Monte Carlo ($400{,}000$ samples): $\int\rho\,(y/r)\approx0.08446\pm0.00009$ and $\int\rho h\approx0.26396\pm0.00028$, inside the code's bounds ($\le0.085000$ and $\ge0.263330$ respectively). A coarser grid gave a worse total ($1.01573$), confirming refinement tightens the bound in the right direction.
- Every upper/lower bound direction in `mean` was verified: box counts of vectors certainly/possibly in the shell via exact integer comparisons of squared lengths against $1$ and $\frac14$; the case split on those counts for $y$ and $y/r$ bounds; the weights and denominators ($M:200N^3$, $C:504000N^3$, $V:20000N^4$); the crude bounds on $u<\frac1{64}$; and the Python finish (mass, $\delta_\rho$ from below, first term and variance from above, monotonicity of the $\frac12(\sqrt{\mathrm{var}+\mathrm{gap}^2}-\mathrm{gap})$ bound, and the $\kappa=3.05$ limit term). Boundary cases where a pointwise bound could fail form a null set and do not affect the integrals.
- Exactness: the C++ code uses integers and `__int128` only (largest scale $\mathrm{ONE}\approx1.2\times10^{22}$, far from overflow); $\theta$ is stored as integers in units of $1/100$ with symmetry asserted. The Python code uses `Fraction` only, with decimal bounds $3.14159265358979<\pi<3.14159265358980$ and $1.20205690<\zeta(3)<1.20205691$ used in the correct directions, and a rigorous rational square-root upper bound. Floating point appears only in display and in the shell program's worst-ratio printout; all decisions are integer assertions.
- Finite-range code: in `shell`, orbit representatives, plane grouping by normalized $p\times q$ keys (injectivity guarded by a coordinate bound), the $r=2$ orbit-pair selection rule, and the final integer assertions $S\le n^2$, $K\ge3n+4$ were all checked; the greediness of the selection order does not affect validity. In `small`, the builder is a heuristic truncated to a coordinate box, but the verifier recounts distinctness, counts, and incidences from the statement alone, so truncation cannot invalidate a pass.
- Two minor wording differences from an earlier draft were noted and are corrected in [proof.md](proof.md) §5: the box widths are $1/4096$ in $u$ and $1/8192$ in $s$ for the $y$ and $y/r$ bounds (coarser for the variance bound), not a uniform "4096 cells"; and the case split in code is equivalent to, or tighter than, "allow all possible values of $r$".

## Not checked / remaining gaps

- The full `shell` computation (all $101$ shells, even $82\le n\le20000$ apart from $132,134,136$) was not rerun in review; see the samples above. Running `python3 code/check_014_all.py shell` reproduces it (about 20 minutes on 4 cores, as reported).
- No human refereeing. The mathematics and computation reviews were AI reviews.
- Siegel's and Rogers' formulas (§3(a)–(c)) and the Eisenstein-series facts in §3(d) are used in standard form; the originals were not re-read.
- Novelty is at the "no proof found" level, with the gaps listed in [novelty.md](novelty.md) (Bhargava §12 not re-read in the final pass; Sah's original not located).
- For $n\ge20000$ the argument is an existence proof; no explicit lattice is produced.
