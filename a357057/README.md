# A357057: boundary-ratio prime pattern for A356886

Hoechang Ray Kim, 30 December 2026.

**Result.** For the Doudna variant $a=$ A356886, the boundary ratio
$b(n)=a(2^n+1)/a(2^n-1)$ (A357057) satisfies $b(1)=b(2)=b(3)=3$, and
from $n=4$ on it consists of blocks of length $s+2$ ($s=1,2,\dots$):
a repeated prime, then $s$ primes standing alone, then the next prime
repeated, then $s+1$ primes standing alone, and so on. Every prime
from $5$ on occurs once or twice consecutively, in order. This proves
Scheuerle's conjecture on A357057, with the initial terms fixed as
stated.

**Verification.** Human (paper) proof in [proof.md](proof.md),
adversarially reviewed (see [verify.md](verify.md)); numerical sanity
check in [verify.py](verify.py) (with [gen.py](gen.py)), generating
A356886 up to $2^{18}+1$ from the definition. No Lean formalization.
The proof does not reprove that $a$ is a permutation; it uses only
distinctness and the prime positions $a(2^j-1)=p_j$, both proved in
the note.

**Novelty.** "No earlier proof found" level only; see
[novelty.md](novelty.md) for the places checked and the recorded
gaps. Permutation/primes-in-order for A356886 is prior work and is
not claimed.
