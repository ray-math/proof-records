# Arbitrarily long extremal abelian-square-free words over four letters

Hoechang Ray Kim

2027-01-01

## Result

An *abelian square* is a nonempty word $XY$ with $|X|=|Y|$ and $X,Y$ having
the same number of occurrences of each letter. A word over
$\{a,b,c,d\}$ is *extremal* if it contains no abelian square, but inserting
any one letter at any position (including both ends) creates an abelian
square. Ter-Saakov and Zhang conjectured (Conjecture 4.2 of
arXiv:2009.10186) that there are infinitely many extremal
abelian-square-free words over a four-letter alphabet.

We prove this conjecture. The words are
$$W_m = L\,\varphi^m(a)\,R\qquad(m\ge 2),$$
where $\varphi$ is Keränen's abelian-square-free morphism of length 85,
$$L=\texttt{dcdacdbcbacbcdacabadb},\qquad
  R=\texttt{bcdbdabcdacabcadbcbdbca},$$
and $\varphi(a)$ is
`abcacdcbcdcadcdbdabacabadbabcbdbcbacbcdcacbabdabacadcbcdcacdbcbacbcdcacdcbdcdadbdcbca`,
with $\varphi(b),\varphi(c),\varphi(d)$ obtained by the cyclic permutation
$a\to b\to c\to d\to a$. The lengths $|W_m|=85^m+44$ are unbounded.

The proof is a human argument whose finite parts are certified by
`verify.py`. No Lean formalization is claimed.

## Ingredients

1. **Keränen's theorem.** $\varphi$ preserves abelian-square-freeness:
   if $u$ is abelian-square-free then so is $\varphi(u)$ (Keränen 1992).
   In particular $\varphi^m(a)$ is abelian-square-free. Adjacent letters
   of an abelian-square-free word are distinct, since $aa$ is an abelian
   square.
2. **Finite insertion checks** (`verify.py`, `finite_checks`):
   - (Internal) For every triple of blocks
     $\varphi(\alpha)\varphi(\beta)\varphi(\gamma)$ with
     $\alpha\ne\beta$, $\beta\ne\gamma$, every insertion into the middle
     block (including both seams) creates an abelian square of length at
     most 14 containing the inserted letter.
   - (First block) $\varphi^m(a)$ begins with $\varphi(a)\varphi(b)$ for
     $m\ge2$; every insertion into the first block at position $p\ge1$
     creates an abelian square inside the inserted $\varphi(a)\varphi(b)$.
   - (Last block) $\varphi^m(a)$ ends with $\varphi(c)\varphi(a)$; every
     insertion into the last block creates an abelian square inside the
     inserted $\varphi(c)\varphi(a)$, except inserting `a` at position 83
     of the last block and the three appends $b,c,d$. The position-83
     insertion is blocked once $R$ follows: the inserted
     $\varphi(c)\varphi(a)R$ contains an abelian square through the
     inserted letter.
   - (Caps) $L+\varphi(a)[:40]$ is abelian-square-free and every
     insertion at a position $\le|L|$ into it creates an abelian square.
     Likewise $\mathrm{suf}_{40}(\varphi(c)\varphi(a))+R$ is
     abelian-square-free and every insertion at a position in the $R$
     part (including the junction and the final append) creates an
     abelian square.
3. **Crossing exclusion** (finite automaton, below): $W_m$ contains no
   abelian square crossing the $L\mid\varphi^m(a)$ junction, none
   crossing the $\varphi^m(a)\mid R$ junction, and none starting in $L$
   and ending in $R$.

## $W_m$ is extremal

Insertions in $L$ or at the left junction are blocked by the cap check,
since $L+\varphi(a)[:40]$ is a prefix of $W_m$. Insertions in the first
block at $p\ge1$ are blocked inside $\varphi(a)\varphi(b)$. Insertions
in any other block except the last are blocked by the internal triple
check applied to that block and its neighbours in $\varphi^m(a)$
(the parent word $\varphi^{m-1}(a)$ has distinct adjacent letters).
Insertions in the last block are blocked by the last-block check, with
$R$ covering position 83. Insertions in $R$, at the right junction, and
the final append are blocked by the right cap check, since
$\mathrm{suf}_{40}(\varphi(c)\varphi(a))+R$ is a suffix of $W_m$.

## $W_m$ is abelian-square-free

Classify a square by where it starts and ends: inside $L$, inside
$\varphi^m(a)$ (Keränen), inside $R$, crossing the left junction and
ending in the core, starting in the core and crossing the right
junction, or starting in $L$ and ending in $R$ (spanning). The cap
checks exclude the first and third; it remains to exclude the last
three. This uses two discrepancy functionals. For a word $w$ let
$$\psi(w)=\sum \text{weights},\quad
  a\mapsto1,\ b\mapsto i,\ c\mapsto-1,\ d\mapsto -i,$$
$$\chi(w)=\#a-\#b+\#c-\#d.$$
Together with $|w|$, the pair $(\psi,\chi)$ determines the Parikh vector
of $w$, so an abelian square $XY$ satisfies $\psi(X)=\psi(Y)$ and
$\chi(X)=\chi(Y)$. Direct computation gives, for every letter $\alpha$,
$$\psi(\varphi(\alpha))=\lambda\,\psi(\alpha),\quad \lambda=-8+3i,
  \qquad \chi(\varphi(\alpha))=7\chi(\alpha),$$
and the same for the reversed morphism
$\varphi^{\mathrm{rev}}(\alpha)=\mathrm{reverse}(\varphi(\alpha))$,
whose letter counts agree with $\varphi$.

Write $D_\psi(u)=\psi(\text{core}[:u])$ and $D_\chi(u)$ similarly, where
core $=\varphi^m(a)$ is a prefix of the fixed point of $\varphi$.
For $u=85q+r$,
$$D_\psi(u)=\lambda D_\psi(q)+e(r,\mathrm{core}[q]),\qquad
  D_\chi(u)=7D_\chi(q)+c(r,\mathrm{core}[q]),$$
where $e(r,\alpha)=\psi(\varphi(\alpha)[:r])$ and
$c(r,\alpha)=\chi(\varphi(\alpha)[:r])$ are explicit finite tables.

### Left junction

Suppose a square $XY$, $|X|=|Y|=t$, starts at position $|L|-s$,
$1\le s\le|L|$, and ends inside the core. If $t\le s$ the square ends by position $|L|+s\le42<61$, so it lies in
$L+\varphi(a)[:40]$, excluded by the cap check. Assume $t>s$ and put
$u=t-s\ge1$. Then $X=\mathrm{suffix}_s(L)+\mathrm{core}[:u]$ and
$Y=\mathrm{core}[u:2u+s]$, so
$$2D_\psi(u)-D_\psi(2u+s)=-\psi(\mathrm{suffix}_s(L)),\qquad
  2D_\chi(u)-D_\chi(2u+s)=-\chi(\mathrm{suffix}_s(L)).\tag{*}$$
Write $u=85q+r$, $\mathrm{carry}=\lfloor(2r+s)/85\rfloor$,
$r'=(2r+s)\bmod 85$. By the recursion, $(*)$ becomes
$$\lambda V+2e(r,A)-e(r',B)=T_\psi,\qquad
  7X+2c(r,A)-c(r',B)=T_\chi,$$
where $A=\mathrm{core}[q]$, $B=\mathrm{core}[2q+\mathrm{carry}]$,
$V=2D_\psi(q)-D_\psi(2q+\mathrm{carry})$,
$X=2D_\chi(q)-D_\chi(2q+\mathrm{carry})$, and $T_\psi,T_\chi$ are the
right sides of $(*)$. The tables give $|2e-e|\le28.47$ and $|2c-c|\le27$ (computed in
`verify.py`), and $|T_\psi|\le3$, $|T_\chi|\le2$ for this cap; hence
$|V|\le3.7$ and $|X|\le4.2$ initially, and if $|V|,|X|\le8$ at some
scale then the child satisfies $|V'|\le(8+28.47)/\sqrt{73}\le4.3$ and
$|X'|\le(8+27)/7=5$, so the bound $8$ propagates to all smaller scales. A state is
$(\mathrm{carry},V,X,A,B)$. If $q=85q'+r_q$ then the child state is
$(c_2,V',X',A',B')$ with $c_2=\lfloor(2r_q+\mathrm{carry})/85\rfloor$,
$A=\varphi(A')[r_q]$, $B=\varphi(B')[(2r_q+\mathrm{carry})\bmod85]$, and
$V=\lambda V'+2e(r_q,A')-e(r_2,B')$, $X=7X'+2c(r_q,A')-c(r_2,B')$,
using $\mathrm{core}[85n+j]=\varphi(\mathrm{core}[n])[j]$ (also valid
at the boundary index $85^{m-1}$, reading core as a prefix of the fixed
point).
The base states are $q=0$: $A=a$, $B=\mathrm{core}[c]$,
$V=-D_\psi(c)$, $X=-D_\chi(c)$ for $c\in\{0,1,2\}$.
`verify.py` builds all states that can reach a base state (202 states)
by reverse breadth-first search and checks that no initial configuration
$(s,r,A,B,V,X)$ satisfying the displayed equations is among them.
Hence no square crosses the left junction.

### Right junction

Reverse $W_m$. The reversed core is $(\varphi^{\mathrm{rev}})^m(a)$,
the left cap is $\mathrm{reverse}(R)$, and a square crossing the right
junction of $W_m$ reverses to a square crossing the left junction of
the reversed word. The same automaton with $\varphi^{\mathrm{rev}}$
(144 states) excludes it; the case $t\le s$ lies in
$\mathrm{reverse}(\mathrm{suf}_{40}(\varphi(c)\varphi(a))+R)$, which is
abelian-square-free by the cap check.

### Spanning the core

Suppose a square starts in $L$ at distance $s$ from the junction and
ends in $R$ at distance $j$ past the right junction. Its segment is
$\mathrm{suffix}_s(L)+\mathrm{core}+\mathrm{prefix}_j(R)$ of length
$s+85^m+j=2t$, and with $u=t-s=(85^m+j-s)/2$,
$$2D_\psi(u)-\lambda^m=\psi(\mathrm{prefix}_j(R))-\psi(\mathrm{suffix}_s(L)),
  \qquad
  2D_\chi(u)-7^m=\chi(\mathrm{prefix}_j(R))-\chi(\mathrm{suffix}_s(L)),$$
using $\psi(\mathrm{core})=\lambda^m$ and $\chi(\mathrm{core})=7^m$.
Put $d=j-s$, $G=2D_\psi(u)-\lambda^m$, $H=2D_\chi(u)-7^m$,
$A=\mathrm{core}[\lfloor u/85\rfloor]$. Writing $u=85q+r$ gives
$d-2r=85k$ with $k\in\{-2,-1,0\}$, and
$G=\lambda G'+2e(r,A)$, $H=7H'+2c(r,A)$ for the analogous quantities
$G',H'$ at level $m-1$ with offset $k$; also
$A=\varphi(A')[r_q]$ where $r_q=q\bmod85$ and $A'$ is the child letter.
Base states are $m=0$, $d=\pm1$, $u=(1+d)/2$, $G=H=2u-1$, $A=a$.
The targets satisfy $|G|\le4.5$, $|H|\le5$ and the tables give
$|e|\le9.49$, $|c|\le9$, so children satisfy $|G'|\le2.8$,
$|H'|\le3.3$ whenever $|G|,|H|\le10$; the search bound $10$ is safe.
`verify.py` builds all states reaching a base state and all states
reaching one in at least one step ($m\ge1$); no pair $(s,j)$ gives a
target state in the latter set. Hence no square spans the core.

This completes the proof. $\square$

## Novelty and prior work

The conjecture is Ter-Saakov–Zhang, Conjecture 4.2 (arXiv:2009.10186);
the shortest example `abcdbacbdcba` is theirs. Grytczuk–Kordulewski
(2021) still cite it as a conjecture. A Zenodo record
(10.5281/zenodo.23930689, 2026-11-03, unreviewed) claims insertion
rigidity for *circular* abelian-square-free words from the same
substitutions; that claim does not by itself settle the linear problem,
because insertions near the ends of a linearization are not certified
(the witnessing square may wrap the cut). Our internal triple check
independently verifies the needed rigidity for $\varphi$ (witness
length at most 14). The new parts are the boundary caps $L,R$ and the
automaton exclusion of junction-crossing and spanning squares.
Novelty level: no prior proof of the linear statement was found in the
places listed in `novelty.md`; this is a "not found" statement, not a
priority claim over the circular result.

## Verification

`python3 verify.py` reruns all finite checks and both automata and
prints `ALL CHECKS PASSED`. As a sanity check, $W_2$ (length 7269) and
$W_3$ (length 614169) were also checked directly for junction-crossing
squares by an independent prefix-count computation; none exist.
