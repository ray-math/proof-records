# Rich lines: $3n+4$ lines through $n^2$ points for every even $n\ge 6$

Hoechang Ray Kim · 1 Jan 2027

**Result.** For every even $n\ge 6$, $n^2$ distinct points in the real plane can be placed so that at least $3n+4$ distinct lines each pass through at least $n$ of the points; moreover $\liminf T_n(n^2)/n\ge 3.05$, where $T_n(n^2)$ is the maximum number of lines through at least $n$ of $n^2$ points.

This answers Problems 1–3 in §12 of Bhargava (arXiv:2612.44130) affirmatively, as stated there. The known upper bound quoted there is $4.48n$. Lines are counted with **at least** $n$ points; the stronger "exactly $n$, and none with more" question is not addressed.

## Novelty

Level: **no proof found**. No earlier record containing this claim was found; this is not a claim of priority. Elkies gave $3n+3$ for every even $n>2$, Sah gave the constant $3$, and Bhargava gave $3n+4$ or more only in certain congruence classes and for even $6\le n\le 30$, leaving all even $n$ and any constant $>3$ as open problems. Details and the search list, including its gaps, are in [novelty.md](novelty.md).

## Verification scope

- This is a hand proof plus exact integer/rational computation. It has **not** had human refereeing. Two AI reviews (mathematics, §§2–4; computation, §§5–6) are summarized in [verify.md](verify.md), and the exposition gaps they found are fixed in [proof.md](proof.md).
- Lean verification exists only for separate, weaker statements: $n=32$; every even $n\le 200$; and $T_n(n^2)\ge 3.01n$ for all sufficiently large $n$ (with no explicit threshold, by a different argument). **There is no Lean proof of the full theorem** (every even $n\ge 6$ with $3n+4$ lines), and no Lean files are included in this folder. The even $n$ between the Lean ranges rest on the argument and computation here.
- The computation splits as: explicit point/line placements for even $14\le n\le 80$ and $n=132,134,136$; an orbit-counting integer computation for the remaining even $82\le n\le 20000$; and a rigorous integral-box estimate for $n\ge 20000$ (odd $n$ included). The $n=6,8,10,12$ cases are covered by the separate Lean check mentioned above, not by the code here.
- In the computation review, the `mean` and `small` parts were rerun in full and passed, but the `shell` part was only sampled: **the full shell computation (all 101 shells) was not rerun**. See [verify.md](verify.md) for exactly what was and was not checked.

## Contents

- [proof.md](proof.md) — the full proof in English.
- [novelty.md](novelty.md) — prior results and the novelty search, with its limits.
- [verify.md](verify.md) — what was checked, what was rerun, and what remains unchecked.
- `code/` — `check_014_all.py` (driver; Python standard library only, compiles the C++ parts with `g++`), `mean_014.cpp`, `shell_014.cpp`, `shell_014_review.cpp` (an independently written second shell checker), and `all-even.json` (parameters, including the weight matrix $\theta$).

## Reproducing the computation

From this directory:

```sh
python3 code/check_014_all.py small   # even 14..80, 132, 134, 136: explicit placements
python3 code/check_014_all.py shell   # even 82..20000: orbit-wise integer count
python3 code/check_014_all.py mean    # the n >= 20000 estimate
python3 code/check_014_all.py all
```

Reported timings on 4 cores were roughly 15 seconds, 20 minutes, and 1 minute respectively. All decisions in the code are integer or rational comparisons; floating point is used only for display.
