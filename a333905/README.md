# A333905: closed form, with a correction to Barker's recurrence

Author: Hoechang Ray Kim, 2026-12-29.

The lexicographically earliest sequence of distinct positive integers
$a$ with $a(n)\mid$ concatenation of $a(n+1)$ and $a(n+2)$ for all $n$
(OEIS A333905) is $1,2,3,4,5,6,10,8$, then
$a(2k+7)=10\cdot2^k$, $a(2k+8)=8\cdot2^k$ for $k\ge0$.
Barker's conjectured recurrence $a(n)=2a(n-2)$ for $n>6$ is false as
stated ($a(8)=8\ne12$); the correct range is $n>8$, and Barker's
generating function holds.

Proof: [proof.md](proof.md). Adversarial verification:
[verify.md](verify.md) (three corrections found and applied).
Numerical sanity check: [verify.py](verify.py).

Novelty: checked 2026-12-29 (OEIS, Left to Solve item page, GitHub,
arXiv, SSRN, Formal Conjectures, Palomar, Zenodo index search,
framing literature, sibling A085946); no prior proof found. This is a
"no proof found" classification, not a proof that none exists. The
Zenodo check was index-level (`site:zenodo.org A333905`, no results);
direct site search was blocked by 403 in an earlier check.
