# Sun Conjecture 1.2(i), remaining slice — final framing and novelty check

Date: 2026-12-30

## Verdict

**Not a "do not start" verdict.** Among the truncated-hypergeometric
general theorems and the follow-up records after Mao checked below, none
was found that contains or closes the slice below. Novelty is not asserted;
it is assessed only at the level of **"no proof was found."**

The remaining slice is: for a prime $p>3$ with $p\equiv2\pmod3$ and an
integer $a>1$,

$$
\sum_{k=0}^{\lfloor 5p^a/6\rfloor}\frac{\binom{2k}{k}}{16^k}
\equiv\left(\frac{3}{p^a}\right)\pmod{p^2},
$$

where the right-hand side is the Jacobi symbol.

## Original source and the range already closed

- Original source: Z.-W. Sun, *Fibonacci numbers modulo cubes of primes*,
  Taiwanese J. Math. 17 (2013), no. 5, 1523–1543. Conjecture 1.2(i) asserts
  the congruence above for an odd prime $p$, $a\ge1$, under the condition
  "$p\equiv1\pmod3$ or $a>1$". PDF: <http://maths.nju.edu.cn/~zwsun/147u.pdf>
- Corollary 1.1 of the same paper already contains the half-sum
  $$
  \sum_{k=0}^{(p^a-1)/2}\frac{\binom{2k}{k}}{16^k}
  \equiv\left(\frac{3}{p^a}\right)\pmod{p^2}.
  $$
  Hence the heart of the remaining slice is showing that the tail from
  $k=(p^a+1)/2$ to $\lfloor5p^a/6\rfloor$ sums to $0\pmod{p^2}$.
- Guo-shuai Mao, *On a Supercongruence Conjecture of Z.-W. Sun*,
  Chin. Ann. Math. Ser. B 43(3), 2022, 417–424,
  DOI `10.1007/s11401-022-0332-7`, arXiv:`2003.14221`. Both the abstract and
  Theorem 1.1 are a partial proof under the assumption $p\equiv1\pmod3$,
  for all $a\ge1$. Thus $p>3$, $p\equiv2\pmod3$, $a>1$ lies outside Mao's
  range.
- The case $p=3$, $a>1$ is also included in the original conjecture but is
  excluded from both this slice and Mao's range, so it needs a separate
  check.
- The case $a=1$, $p\equiv2\pmod3$ is not part of the original conjecture
  and is in fact false in general. Example: at $p=5$ the left side is $14$
  and the right side is $-1\pmod{25}$.
- Numerical checks from the candidate file: $(p,a)=(5,2):1=1$,
  $(5,3):24=-1$, $(11,2):1=1$, $(11,3):1=1$, $(17,2):1=1\pmod{p^2}$.

## Framing recheck

Since the summand satisfies

$$
\frac{\binom{2k}{k}}{16^k}
=\frac{(1/2)_k}{k!}\left(\frac14\right)^k,
$$

the sum is a truncation of the degenerate series

$$
{}_2F_1\!\left[\begin{matrix}1/2,&1\\&1\end{matrix};\frac14\right]_{\lfloor5p^a/6\rfloor}
\qquad\text{or}\qquad {}_1F_0[1/2;;1/4].
$$

It matters that this is not a generic nondegenerate
${}_2F_1[x,1-x;1;1]$-type sum.

| Candidate general theorem / related result | Why it does not contain this slice |
|---|---|
| Ling Long, Ravi Ramakrishna, *Some supercongruences occurring in truncated hypergeometric series*, Adv. Math. 290 (2016), 773–808, arXiv:`1403.5232` | Mainly results for a prime $p$ with truncation bound $p-1$, for specific ${}_3F_2$, ${}_7F_6$, etc. No case with bound $\lfloor5p^a/6\rfloor$, $a>1$, $p\equiv2\pmod3$. |
| Ji-Cai Liu, *Congruences for truncated hypergeometric series ${}_2F_1$*, Bull. Aust. Math. Soc. 96 (2017), 14–23, DOI `10.1017/S0004972717000181` | Theorem 1.3 concerns ${}_2F_1[x,1-x;1;1]_{np-1}$ for $x\in\{1/2,1/3,1/4,1/6\}$; taking $n=p^{r-1}$ gives prime-power truncation $p^r-1$. But these are squared-type sums such as $\binom{2k}{k}^2/16^k$ with bound $p^r-1$, unlike the single $\binom{2k}{k}/16^k$ with bound $\lfloor5p^a/6\rfloor$ here. |
| Ji-Cai Liu, *Supercongruences involving $p$-adic Gamma functions*, arXiv:`1611.07686` | Truncation bound $p-1$, parameters $-a,a+1$, $z=1/2$, etc. Does not match this slice's summand, bound, or prime-power condition. |
| Guo-Shuai Mao, Hao Pan, *$p$-adic analogues of hypergeometric identities*, arXiv:`1703.01215` | Centered on congruences with truncation bound $p-1$, such as the $p$-adic Gauss identity. Does not contain the $\lfloor5p^a/6\rfloor$ prime-power slice. |
| Guo-Shuai Mao, Roberto Tauraso, *Three pairs of congruences concerning sums of central binomial coefficients*, arXiv:`2004.09155` | Treats sums of the form $\sum_{k\le\lfloor ap/r\rfloor}\binom{2k}{k}x^k\pmod{p^2}$, but under the assumption $p\equiv1\pmod r$ and with prime exponent only, i.e. $a=1$ in the present notation. The pairs in Theorem 1 assume $p\equiv1\pmod3$ or $p\equiv1\pmod5$. The paper itself cites $\sum_{k=0}^{\lfloor5p/6\rfloor}\binom{2k}{k}/16^k\equiv(3/p)\pmod{p^2}$ for the case $p\equiv1\pmod3$. |
| Sun's half-sum theorem and Victor J. W. Guo, *Proof of a supercongruence conjectured by Sun through a q-microscope*, arXiv:`1912.08070` | Treat half-sums with bound $(p^a-1)/2$ or $(pm-1)/2$. Usable as a starting point, but they do not give the bound $\lfloor5p^a/6\rfloor$ itself. |
| Dwork-type general theorems | Mainly treat ratios such as $F(t)_{<p^s}/[F'(t^p)]_{<p^s}$ and truncations $<p^s$. No theorem was found evaluating the single central-binomial sum up to $\lfloor5p^a/6\rfloor$ as $(3/p^a)$. |

Similar but different prime-power results were also checked. Pan–Sun proved
$\sum_{k\le\lfloor3p^a/4\rfloor}\binom{-1/2}{k}\equiv(2/p^a)\pmod{p^2}$ when
$p\equiv1\pmod4$ or $a>1$, and Mao–Sun proved
$\sum_{k\le\lfloor3p^a/4\rfloor}\binom{2k}{k}^2/16^k\equiv(-1/p^a)\pmod{p^3}$
under the same condition. Both are different sums. Still, the pattern "the
obstruction disappears once $a>1$" supports the plausibility of this slice.

## Search of follow-up records after Mao

On 2026-12-30 the following exact-form and citation searches were run.

- `"5p^a" "16^k" supercongruence Sun`
- `"floor(5p" binomial congruence Sun conjecture`
- `"Conjecture 1.2(i)" Sun "16^k"`
- `"5/6 p^a" binomial 16^k congruence`
- `"2003.14221" Mao Sun supercongruence cited`
- `"On a supercongruence conjecture of Z.-W. Sun" Mao cited 2023 OR 2024 OR 2025 OR 2026`
- Zenodo: `site:zenodo.org Sun supercongruence central binomial 16^k Mao`
- SSRN: `site:ssrn.com Sun supercongruence central binomial Mao conjecture`
- GitHub: `site:github.com Sun supercongruence "5p" binomial 16`

The core results were Mao 2020/2022 and Mao–Tauraso 2020; no later paper,
preprint, or Zenodo/SSRN/GitHub record closing $p\equiv2\pmod3$, $a>1$ was
found. The Zenodo and GitHub searches returned only other Sun-congruence
records. OpenAIRE showed one citation of Mao's paper, but exactly which
paper that is was not independently confirmed in this check. That
Mao–Tauraso cites the Mao preprint was confirmed from the original text.

## Remaining gaps and cautions

- Per the candidate file `~/workspace/proactivity/cand-20261230d-2.md`, no
  corresponding entry was found on Left to Solve, and with no item page to
  open, attempter counts and reductions cannot be confirmed. The Left to
  Solve item page was not newly opened directly in this check, so this gap
  remains as is.
- Per the same candidate file, no corresponding entry was found in Formal
  Conjectures or Palomar either. Those two were not re-searched in this
  check and are recorded as earlier checks.
- If $a$ is even then $p^a\equiv1\pmod6$, close in shape to Mao's case; if
  $a$ is odd and $\ge3$ then $p^a\equiv5\pmod6$ and the floor and sign
  computations differ. The difficulty of adapting a proof may differ
  between the two cases.
- The candidate file estimated the success probability at about 55%. This
  is separate from the novelty assessment.

## Conclusion

The slice is not contained in the general theorems checked, and no closing
result was found in the follow-up records after Mao, so this is **not a
"do not start" verdict**. Novelty, however, is only at the level of **"no
proof was found,"** and work should proceed with the Left to Solve gap and
the exclusion of $p=3$, $a>1$ stated explicitly.
