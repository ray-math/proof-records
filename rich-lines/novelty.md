# Novelty check

1 Jan 2027

Claim: for every even $n\ge6$, $n^2$ points with at least $3n+4$ lines through at least $n$ points each, and $\liminf T_n(n^2)/n\ge3.05$.

## Verdict

No earlier record containing this claim was found. Novelty is stated only at the level of **"no proof found"**; no priority is claimed. The partial overlaps are below, and what remains outside them is the new part of the claim.

- Elkies: a construction with $3n+3$ lines for every even $n>2$, and the optimality question (Question 1a). Neither $3n+4$ for all even $n$ nor a constant $>3$.
- Sah [Sa87]: $(3+o(1))n$ lines. The ratio lower bound reaches $3$ only, not $3.05$.
- Bhargava (arXiv:2612.44130, 28 Dec 2026): $3n+6$ for $n\equiv4\pmod6$, $3n+4$ for $n\equiv30\pmod{60}$, $3n+5$ for $n\equiv26\pmod{60}$, more than $3n+3$ for even $6\le n\le30$, an upper bound of $4.48n$, and a $3n+O(n^{5/6})$ upper bound for a restricted class of constructions. All even $n$ with $3n+4$, and any constant $c>3$, remain open Problems 1–3 in §12 there, so the claim is not contained in it; instead this confirms the claim is exactly an unresolved question there.

## What was checked

- Left to Solve, main entry: `https://lefttosolve.com/p/arxiv-2612.44130` opened directly and confirmed 404. Site search also showed no main entry for rich lines.
- Bhargava, arXiv:2612.44130: abstract and the ranges of the theorems compared directly (above). The wording of §12 Problems 1–3 matches the earlier direct-reading record and the abstract's ranges; in this pass the PDF fetch returned the abstract page, so §12 was **not re-read** — a small remaining gap.
- Balko–Sheffer–Tang, arXiv:2210.04821, full text: Theorem 1.2 gives an incidence lower bound $I\ge(c+o(1))|P|^{2/3}|L|^{2/3}$ with $c\approx1.27$ for a grid-rectangle construction. With $|P|=n^2$ and $|L|\approx3n$ this is about $2.64n^2$ incidences, below an average of $n$ points per line, so it implies neither $3n+4$ $n$-rich lines nor the constant $3.05$.
- Currier, arXiv:2510.09769, full text: Theorem 1.3 gives $\Omega_\Lambda(N^2/r^3)$ $r$-rich lines for $r\le C'N^\alpha$, with hidden constants. At the boundary $N=n^2$, $r=n$ it gives no explicit constant $>3$.
- Sah's constant $3$: the Erdős Problem 1069 page and FormalConjectures 1069 record [Sa87] Sah, *The rich line problem of P. Erdős* (1987), 123–125, and the $(3+o(1))n^{1/2}$ construction. The original text itself was not found online.
- Elkies, original text (math/0612749): the $3n+3$ construction and Question 1a checked directly.
- Erdős Problem 1069 page: read directly. The optimal constant is recorded as unknown, with Sah's $3$ as the current record. The page was last modified 2 Oct 2025, so it does not reflect Bhargava.
- Zenodo / SSRN / isitsolved / recent arXiv search: queries including `rich lines 3n+3`, `2612.44130`, and Szemerédi–Trotter constants. No related solution claim (SSRN and isitsolved: no results; Zenodo: only unrelated items such as Erdős 588).
- Exact-number searches: `"3.05" rich lines`, `"1024 points" "100 lines"`, `"3n+4" "n^2 points"`, `liminf T_n` — no record matching the claim. The $3n+4$ search hits only Bhargava's congruence-class results.

An earlier pass (30 Dec 2026) also searched the web, GitHub repositories/issues/code, and Erdős Problem 1069, and found no construction with constant $>3$; Balko–Sheffer–Tang and Currier were then checked only through automated summaries, and Sah's original was not read. The 1 Jan 2027 pass above supersedes that where they differ.

## Conclusion

Apart from the partial results (Elkies $3n+3$, Sah's constant $3$, Bhargava's congruence classes and $n\le30$), no prior record of $3n+4$ for every even $n\ge6$ or of $\liminf\ge3.05$ was found. The gaps noted above (Bhargava §12 not re-read in the last pass, Sah's original not located) remain, and no claim of being first is made.
