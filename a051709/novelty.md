# A051709 novelty recheck (2026-12-29)

Claim: for f(n) = σ(n) + φ(n) − 2n = k with k ≥ 3 fixed, there are finitely many solutions. Bonus bound: n ≤ (k−1)^3.

## Conclusion first

- **We did not find an existing proof.** We found no record stating either the finiteness or the bound n ≤ (k−1)^3.
- The OEIS entry itself still says "It seems" (conjectural wording). That is, in the public record it still appears to be unsolved.
- However, this is "not found," not "does not exist." Because the proof is short, there is a substantial risk that it exists quietly somewhere (a textbook exercise solution, a forum reply, etc.).
- The novelty value is weak to moderate. Given the Helenius recurrence (2015) and the Firoozbakht identity (2015) below, finiteness is almost a trivial corollary, so the most that can be claimed is "the first explicit statement, proof, and bound that we found." It must not be described as a major new theorem.
- The D3 estimate (about 50% success including novelty) stands. We do not publish on the basis of negative search results alone.

## Checklist

### 1. The OEIS entry A051709 itself
- https://oeis.org/A051709/internal — revision #58, 2023-12-03, read directly.
- T. D. Noe (2002-08-01): a(n)=0 ⟺ n=1 or prime, a(n)=2 ⟺ product of two distinct primes.
- Jianing Song (2021-06-27): a(n)=1 ⟺ n=p^2, and "It seems that a(n) = k has only finitely many solutions for k >= 3." — observational wording, not a proof.
- The only links are the b-file and Rivera Puzzle 76. No link to a proof of finiteness. No (k−1)^3 bound.
- Verdict: OEIS itself still treats this as unresolved.

### 2. Rivera Puzzle 76
- http://www.primepuzzles.net/puzzles/puzz_076.htm — read in full directly. Jud McCranie·Carlos Rivera, 1999-11.
- Recorded: z(p)=0, z(p^2)=1, z(pq)=2, z(p^3)=p+1, z(p^4)=p(p+1)+1, z(p^k)=1+p+…+p^(k−2), z(pqr)=2(p+q+r), an observation about perfect numbers, and a Subbarao congruence.
- Chris Nash (1999-12-20): proved by Möbius inversion that z(n) ≥ 0, with equality only for n=1 and primes.
- Farideh Firoozbakht (2015-01): the identity f(n) = Σ_{d|n, 1<d<n} (d − φ(d)), positive for composite n. Also mentions the Jordan totient generalization J_k(n)+σ_k(n) > 2n^k.
- **No finiteness for k ≥ 3 and no (k−1)^3 bound.** However, the Firoozbakht identity is material that makes finiteness easy to see (she did not state it herself).

### 3. math-fun / Helenius (2015)
- https://mailman.xmission.com/hyperkitty/list/mathfun@mailman.xmission.com/message/SXQVDDREZXQTVD27D4JJZMBXGV4GHR3L/
- Question from David Wilson (2015-11-20): is φ(n)+σ(n)−2n ≥ 0, and is there an n with value 5?
- Reply from Fred W. Helenius: pointed out that this is Exercise 4.2.21 in Niven–Zuckerman–Montgomery, and proved the classification of f(n)=0 and f(n)≠5 using
  - if p∤n, f(pn) = p·f(n) + σ(n) − φ(n) ≥ p·f(n)
  - if p|n, f(pn) ≥ p·f(n) + 1
  Also recorded f(p^2)=1, f(2^k)=2^(k−1)−1, etc.
- **Finiteness and a bound for general k ≥ 3 are not stated.** However, this recurrence is the closest prior mechanism. Finiteness follows from it almost immediately. It must be cited whenever this is used.

### 4. Textbooks, olympiads, and problem books
- Niven, Zuckerman & Montgomery, *An Introduction to the Theory of Numbers*, 5th edition, Exercise 4.2.21: φ(n)+σ(n) ≥ 2n (including the equality classification). https://solverer.com/solutions/ivan-niven/an-introduction-to-the-theory-of-numbers/exercise-4-2-21::160
- Kvant problem 967 (V. F. Lev): prove σ(n)+φ(n) ≥ 2n. https://brain-kvant.pages.dev/math/967/
- John Voight, MATH 255 assignment (2009-03-18), 7.2.25*: find all n with φ(n)+σ(n)=2n. https://jvoight.github.io/Sp2009-255/255-HW07.pdf
- Literature on the Sándor–Atanassov inequality: only up to φ(n)+σ(n) ≥ 2n. https://ar5iv.labs.arxiv.org/html/2404.17165
- Some problem books attribute this inequality to IMO Short List 1983 (Belgium), but we could not check it against the original. Treat the attribution as unconfirmed.
- **None of these has finiteness or a bound for k ≥ 3.** However, this is based on web search, not an exhaustive check of textbooks.

### 5. MathOverflow / Math StackExchange
- Many searches related to the expression, finiteness, =k, and =5 were performed. No post stating or proving general finiteness or a bound was found.
- Known MSE posts are at the level of k=0 and the inequality: 1215261 (find n with φ(n)+σ(n)=2n), 2888880 (is φ(n)+σ(n) ≥ 2n?).
- MO 318749: boundedness of the iteration a_{n+1} = φ(a_n)+σ(a_n)−a_n. It uses only the inequality and the equality classification, and is unrelated to finiteness for fixed k.
- An MO post related to the Iannucci equation (user142929, last active 2019-09-27) concerns a different equation. https://math.llm-reading.com/en/open-problems/mo-342609
- Limitation: direct reading of MSE post bodies was blocked by policy, so this was checked only through search results and indirect citations.

### 6. arXiv / Zenodo / SSRN
- site:arxiv.org searches for A051709 and the expression: nothing relevant.
- site:zenodo.org searches for A051709 and the expression: nothing relevant. (No direct search inside Zenodo; this is search-engine based.)
- SSRN: only unrelated results.
- Exact search for "sigma(n)+phi(n)=2n+k": no such record. What appears are other problems, such as Iannucci's σ(n)=n+φ(n) and φ(n)=φ(n+k).
- Nearby literature: Douglas E. Iannucci, "On the Equation σ(n) = n + φ(n)", *Journal of Integer Sequences* 20 (2017). A different equation, mentioning the classification of σ(n)+φ(n)=2n only as a forum-level known fact. https://cs.uwaterloo.ca/journals/JIS/VOL20/Iannucci/ian5.html

### 7. GitHub / Left to Solve / Formal Conjectures, etc.
- site:github.com A051709: no results. In general search, only sequence-machine Lean definitions and data code (e.g., A051709 used in the definition of A344996). No proof of finiteness. https://raw.githubusercontent.com/jonmaiga/sequence-machine-data/main/lean/Seq/B004/C004.lean
- Limitation: GitHub code search itself could not be run directly due to login restrictions; this is based on the web index.
- Left to Solve: no A051709 entry (site search returned nothing, consistent with the D3 check). No registration found in Formal Conjectures, Palomar, or Hexagon, or on isitsolved.

### 8. Sister OEIS entries
- A065387 (σ(n)+φ(n)): up to the k=0,1,2 classification and an Atanassov lower bound. No finiteness.
- A278373 (range of A051709): mentions f(pqr)=2(p+q+r). No finiteness. https://oeis.org/A278373
- A278374 (smallest n for each value in the range): computation table only. https://oeis.org/A278374
- A001248 (prime squares): Song's comment connects this to the case a(n)=1.
- A002808 (composite numbers): σ(n)+φ(n) > 2n ⟺ composite, citing Firoozbakht/Rivera.
- A344753 (σ(n)+ψ(n)−2n, the Dedekind ψ analogue): no finiteness claim. https://oeis.org/A344753/internal
- A345001 (an A003415 analogue): no such claim.

### 9. Framing — general theorems that would absorb the claim
No general theorem directly absorbing it was found. Nearby items:

1. **The Helenius recurrence (2015)** — item 3 above. The key material making finiteness a corollary. The largest novelty discount factor.
2. **The Firoozbakht divisor-sum identity (2015)** — item 2 above. Likewise makes finiteness easy to see. She did not state it herself.
3. **Pebody's theorem (A112730)**: if σ(m)−φ(m)=n with n>2, then m ≤ (n−1)^2/4. It concerns a different function (σ−φ), so it does not directly imply our claim, but it shows that the same contributor community explicitly solved and recorded similar finiteness/bound problems. That the A051709 side is empty is meaningful, but it is also a warning that "something this easy may already have been done by someone." https://oeis.org/A112730/internal / Rivera: https://www.primepuzzles.net/puzzles/puzz_343.htm
   - Left to Solve formalized A112730 in Lean as a known result on 2026-11-29: https://lefttosolve.com/p/oeis-a112730
4. **Makowski / Jordan totient inequality**: n^k·τ(n) ≥ J_k(n)+σ_k(n) ≥ 2n^k. Only a generalization of the inequality, not finiteness for a fixed value. http://inf.ucv.ro/~ami/index.php/ami/article/viewFile/395/359
5. **Sándor–Atanassov**: only up to the inequality.
6. **The aliquot − cototient rewriting** f(n)=(σ(n)−n)−(n−φ(n)): only Luca–Pomerance work on composition and independence appears; no finiteness for a fixed difference. https://math.dartmouth.edu/~carlp/alicot3.pdf
7. **The Iannucci equation** σ(n)=n+φ(n): a different, much harder problem.
8. **The (k−1)^3 bound**: no record found, including by exact search.

## Remaining unchecked items (honestly)

- GitHub code search was not run directly (web index only).
- MSE post bodies were not read directly (search and indirect citations only).
- Textbooks were not checked exhaustively (web-search based). The possibility that it is somewhere in a book of exercise solutions cannot be ruled out.
- No direct search inside Zenodo was performed.

## Recommended claim wording

- Acceptable: "We did not find an explicit proof of finiteness for k ≥ 3 or of the bound n ≤ (k−1)^3 in the existing record. OEIS A051709 remains in conjectural wording even after Song's 2021 comment."
- Not acceptable: definitive claims such as "first proof" or "new theorem." Citing the Helenius (2015) and Firoozbakht (2015) material is essential.
- Size of the result: resolving one OEIS comment + an explicit bound. At the level of a short proof-records note / OEIS comment.
