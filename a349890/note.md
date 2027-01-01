# A349890: proof of the permutation conjecture and recurrence

Date: 2027-01-01

## Statement

For an integer \(n\ge1\), put

\[
e(n)=1+\lfloor\log_2 n\rfloor,
\]

so that \(2^{e(n)-1}\le n<2^{e(n)}\). For \(1\le k\le n\), define

\[
T(n,k)=n2^{e(n)}-\frac{4^{e(n)}-1}{3}-\frac{k(k-1)}2.
\]

The result proved here is:

1. The entries \(T(n,k)\), for all \(n\ge1\) and \(1\le k\le n\), are a
   permutation of the positive integers: every positive integer occurs
   exactly once.
2. The recurrence
   \[
   T(n,k)=T(n-1,k)+T(n-1,k-1)
   -T\!\left(n-1-2^{e(n-1)-e(n-2)},k-1\right)
   \]
   holds for every \(n>3\) and \(1<k<n-1\).

The first rows are

\[
\begin{array}{c}
1\\
3,2\\
7,6,4\\
11,10,8,5\\
19,18,16,13,9\\
27,26,24,21,17,12\\
35,34,32,29,25,20,14\\
43,42,40,37,33,28,22,15\\
59,58,56,53,49,44,38,31,23\\
75,74,72,69,65,60,54,47,39,30\\
91,90,88,85,81,76,70,63,55,46,36.
\end{array}
\]

## Notation

For \(e\ge1\), write

\[
C_e=\frac{4^e-1}{3},
\qquad
\operatorname{tri}(b)=\frac{b(b+1)}2\quad(b\ge0).
\]

Say that \(n\) is in block \(e\) when \(2^{e-1}\le n<2^e\), equivalently
\(e(n)=e\). Put \(b=k-1\). Since \(k(k-1)/2=\operatorname{tri}(b)\),

\[
T(n,k)=n2^e-C_e-\operatorname{tri}(b),
\qquad 0\le b\le n-1,
\]

when \(n\) is in block \(e\). Also define the first and last entries in row
\(n\) by

\[
F(n)=T(n,1)=n2^{e(n)}-C_{e(n)},
\qquad
G(n)=T(n,n)=F(n)-\operatorname{tri}(n-1).
\]

All quantities above are integers.

## 1. Monotonicity and block bounds

For every \(t\ge1\),

\[
F(t+1)-F(t)=2^{e(t)}. \tag{1}
\]

Indeed, if \(t\) and \(t+1\) are in the same block \(e\), the difference is
\(2^e\). The remaining case is \(t=2^m-1\), so \(e(t)=m\) and \(t+1=2^m\).
Then

\[
F(2^m)=\frac{2\cdot4^m+1}{3},
\qquad
F(2^m-1)=\frac{2\cdot4^m-3\cdot2^m+1}{3},
\]

whose difference is \(2^m=2^{e(t)}\). Thus \(F\) is strictly increasing.

Moreover,

\[
G(t+1)-G(t)
=F(t+1)-F(t)-t
=2^{e(t)}-t>0, \tag{2}
\]

because \(t<2^{e(t)}\). Hence \(G\) is also strictly increasing. Since
\(G(1)=1\), every row minimum is at least \(1\), so every \(T(n,k)\) is a
positive integer.

Within a row, \(T(n,k)\) decreases as \(k\) increases. Therefore all entries
from block \(e\) lie between

\[
L_e:=G(2^{e-1})
\quad\text{and}\quad
U_e:=F(2^e-1).
\]

Direct computation gives

\[
U_e=\frac{2\cdot4^e-3\cdot2^e+1}{3},
\qquad
L_{e+2}=G(2^{e+1})=\frac{2\cdot4^e+3\cdot2^e+1}{3},
\]

and hence

\[
L_{e+2}-U_e=2^{e+1}>0. \tag{3}
\]

Consequently, entries from blocks whose indices differ by at least \(2\)
cannot be equal: the later block lies entirely above the earlier one. A
repeated value could therefore occur only within one block or in two
adjacent blocks.

## 2. Triangular residues modulo powers of two

The key congruence fact is the following dichotomy.

**Lemma.** Let \(e\ge1\), \(0\le b<2^e\), and \(0\le b'<2^{e+1}\). If

\[
\operatorname{tri}(b')\equiv\operatorname{tri}(b)\pmod{2^e},
\]

then either \(b'=b\) or \(b'=2^{e+1}-b-1\).

**Proof.** The congruence implies that

\[
2\bigl(\operatorname{tri}(b')-\operatorname{tri}(b)\bigr)
=(b'-b)(b'+b+1)
\]

is divisible by \(2^{e+1}\). The two factors have opposite parity, since
their sum is \(2b'+1\), an odd number. Hence the even factor is divisible by
\(2^{e+1}\).

If \(b'-b\) is even, then \(2^{e+1}\mid b'-b\). The bounds give
\(-2^e<b'-b<2^{e+1}\), so \(b'-b=0\).

If \(b'-b\) is odd, then \(2^{e+1}\mid b'+b+1\). Here
\(1\le b'+b+1\le 3\cdot2^e-1<2^{e+2}\), so the only possible positive
multiple of \(2^{e+1}\) in range is \(2^{e+1}\) itself. Thus
\(b'=2^{e+1}-b-1\). This proves the lemma.

In particular, for fixed \(e\),

\[
b\longmapsto\operatorname{tri}(b)\pmod{2^e},
\qquad 0\le b<2^e,
\]

is injective: the reflected alternative would satisfy
\(2^{e+1}-b-1\ge2^e\), outside the allowed range. An injective map from a
finite set of \(2^e\) residues to itself is a bijection. Thus every residue
modulo \(2^e\) is represented by exactly one \(b\) with \(0\le b<2^e\).

## 3. Injectivity

### Within one block

Suppose two entries in block \(e\) have the same value \(v\). Write them as
\(F(n)-\operatorname{tri}(b)\) and \(F(n')-\operatorname{tri}(b')\), where
\(b,b'<2^e\). Since \(F(n)\equiv F(n')\equiv-C_e\pmod{2^e}\),

\[
\operatorname{tri}(b)\equiv\operatorname{tri}(b')
\equiv -v-C_e\pmod{2^e}.
\]

By the bijection in Section 2, \(b=b'\). Then \(F(n)=F(n')\), and strict
monotonicity of \(F\) gives \(n=n'\). Hence the two entries are the same.

### Across adjacent blocks

Suppose the same value occurs in block \(e\) as \((n,b)\) and in block
\(e+1\) as \((n',b')\), where \(b=k-1\) and \(b'=k'-1\). Thus
\(0\le b<2^e\) and \(0\le b'<2^{e+1}\). Equality of values gives

\[
n2^e-C_e-\operatorname{tri}(b)
=
n'2^{e+1}-C_{e+1}-\operatorname{tri}(b').
\]

Since \(C_{e+1}=C_e+4^e\equiv C_e\pmod{2^e}\), reducing modulo \(2^e\) yields

\[
\operatorname{tri}(b')\equiv\operatorname{tri}(b)\pmod{2^e}.
\]

By the lemma, either \(b'=b\) or \(b'=2^{e+1}-b-1\).

If \(b'=b\), equality of values implies \(F(n)=F(n')\), impossible because
\(n<n'\) and \(F\) is strictly increasing.

It remains to exclude the reflected case
\(b'=2^{e+1}-b-1\). A direct expansion gives

\[
\operatorname{tri}(b')-\operatorname{tri}(b)
=2^e\bigl(2^{e+1}-2b-1\bigr). \tag{4}
\]

Equality of the two triangle entries is equivalent to

\[
F(n')-F(n)=\operatorname{tri}(b')-\operatorname{tri}(b).
\]

Using \(F(n)=n2^e-C_e\), \(F(n')=n'2^{e+1}-C_{e+1}\), and
\(C_{e+1}=C_e+4^e\), then dividing by \(2^e\), gives

\[
2n'=n+3\cdot2^e-2b-1. \tag{5}
\]

But \(b'\le n'-1\), so

\[
n'\ge b'+1=2^{e+1}-b,
\qquad
2n'\ge2^{e+2}-2b.
\]

Combining this with (5) gives \(n\ge2^e+1\), contradicting
\(n\le2^e-1\) because \(n\) is in block \(e\).

Therefore there are no repetitions in adjacent blocks. Together with
Section 1 and the within-block argument, the triangle is injective.

## 4. Surjectivity by a minimal-scale inverse construction

Fix an arbitrary positive integer \(v\). For each \(e\ge1\), let \(b_e\) be
the unique integer satisfying

\[
0\le b_e<2^e,
\qquad
\operatorname{tri}(b_e)\equiv -v-C_e\pmod{2^e}. \tag{6}
\]

Existence and uniqueness follow from Section 2. Define

\[
n_e=\frac{v+\operatorname{tri}(b_e)+C_e}{2^e}. \tag{7}
\]

The congruence in (6) says exactly that the numerator is divisible by
\(2^e\), so \(n_e\) is a positive integer.

If for some \(e\) one has

\[
2^{e-1}\le n_e<2^e
\quad\text{and}\quad
b_e<n_e, \tag{8}
\]

then \(n=n_e\) is in block \(e\), and with \(k=b_e+1\) one has
\(1\le k\le n\) and

\[
T(n,k)=n2^e-C_e-\operatorname{tri}(b_e)=v.
\]

Thus it suffices to find an \(e\) satisfying (8).

Choose the **minimal** \(e\ge1\) such that

\[
n_e<2^e. \tag{9}
\]

Such an \(e\) exists. Indeed,
\(\operatorname{tri}(b_e)\le\operatorname{tri}(2^e-1)
=4^e/2-2^{e-1}\) and \(C_e=4^e/3-1/3\), so

\[
n_e
<
\frac{v}{2^e}+\frac{5\cdot2^e}{6}.
\]

If \(4^e>6v\), then \(v/2^e<2^e/6\), and the displayed bound gives
\(n_e<2^e\). Hence some scale satisfies (9), and a minimal one can be
chosen.

### The case \(e=1\)

If the minimal scale is \(e=1\), then \(n_1<2\) and \(n_1\ge1\), so \(n_1=1\).
Also \(b_1\in\{0,1\}\) and \(C_1=1\). If \(b_1=1\), then

\[
n_1=\frac{v+\operatorname{tri}(1)+1}{2}=\frac{v+2}{2}\ge\frac32,
\]

so the integer \(n_1\) would be at least \(2\), a contradiction. Hence
\(b_1=0<n_1=1\), and (8) holds.

### The case \(e>1\)

Minimality gives

\[
n_{e-1}\ge2^{e-1}. \tag{10}
\]

Because \(C_e=C_{e-1}+4^{e-1}\equiv C_{e-1}\pmod{2^{e-1}}\), the defining
congruences imply

\[
\operatorname{tri}(b_e)\equiv\operatorname{tri}(b_{e-1})
\pmod{2^{e-1}}.
\]

Applying the lemma with \(e-1\) in place of \(e\) gives two cases.

**Stay case: \(b_e=b_{e-1}\).** From (7) at scales \(e\) and \(e-1\),

\[
2^e n_e=2^{e-1}n_{e-1}+4^{e-1},
\]

so

\[
2n_e=n_{e-1}+2^{e-1}. \tag{11}
\]

Using (10),

\[
2n_e\ge2^{e-1}+2^{e-1}=2^e,
\qquad n_e\ge2^{e-1}.
\]

Also \(b_e=b_{e-1}\le2^{e-1}-1<2^{e-1}\le n_e\). Thus (8) holds.

**Reflect case: \(b_e=2^e-b_{e-1}-1\).** Write \(a=b_{e-1}\). The same
expansion as in (4), with \(e-1\) in place of \(e\), gives

\[
\operatorname{tri}(b_e)-\operatorname{tri}(a)
=2^{e-1}\bigl(2^e-2a-1\bigr).
\]

Substituting in (7) at the two scales and dividing by \(2^{e-1}\) gives

\[
2n_e=n_{e-1}+2^e-2a-1+2^{e-1}. \tag{12}
\]

First, \(n_e\ge2^{e-1}\): by (10) and \(a\le2^{e-1}-1\), the right side of
(12) is at least

\[
2^{e-1}+2^e-(2^e-1)+2^{e-1}=2^e+1,
\]

so \(2n_e\ge2^e+1\).

Second, \(b_e<n_e\). Since \(b_e=2^e-a-1\), equation (12) gives

\[
2n_e-2b_e
=
\bigl(n_{e-1}+2^e-2a-1+2^{e-1}\bigr)
-\bigl(2^{e+1}-2a-2\bigr)
=
n_{e-1}-2^{e-1}+1
\ge1
\]

by (10). Hence \(b_e<n_e\), and (8) holds in this case too.

Therefore the minimal scale always produces a valid representation of
\(v\). Since \(v\) was arbitrary, the triangle is surjective onto the
positive integers. With injectivity from Section 3, every positive integer
occurs exactly once.

## 5. The recurrence

Let \(n>3\) and \(1<k<n-1\). Put

\[
m=n-1-2^{e(n-1)-e(n-2)}.
\]

The terms \(T(n-1,k)\), \(T(n-1,k-1)\), and \(T(m,k-1)\) are all in the
triangle: \(k\le n-2\), and \(m\) is either \(n-2\) or \(n-3\) as shown
below, while \(k-1\le n-3\).

Because entries with the same column index differ only through \(F\),

\[
T(n,k)-T(n-1,k)=F(n)-F(n-1)
\]

and

\[
T(n-1,k-1)-T(m,k-1)=F(n-1)-F(m).
\]

So the recurrence is equivalent to

\[
F(n)-F(n-1)=F(n-1)-F(m). \tag{13}
\]

Consecutive values of \(e\) differ by \(0\) or \(1\).

If \(e(n-1)=e(n-2)\), then \(m=n-2\). By (1), both sides of (13) equal
\(2^{e(n-1)}=2^{e(n-2)}\).

If \(e(n-1)=e(n-2)+1\), then \(n-1\) is a power of two, say \(n-1=2^r\)
with \(r\ge2\), and \(m=n-3\). The left side of (13) is
\(2^{e(n-1)}=2^{r+1}\) by (1). The right side is

\[
\bigl(F(n-1)-F(n-2)\bigr)+\bigl(F(n-2)-F(n-3)\bigr)
=2^{e(n-2)}+2^{e(n-3)}.
\]

Here \(n-2=2^r-1\) and \(n-3=2^r-2\) both have \(e\)-value \(r\) (including
the boundary case \(r=2\)), so the right side is \(2^r+2^r=2^{r+1}\).
Thus (13), and therefore the recurrence, holds in all cases.

## 6. Finite verification

The proof above is complete without computation. The accompanying
`certificate.py` is an independent finite cross-check. It verifies:

- the first \(12\) rows against the displayed initial triangle;
- direct generation for \(1\le n\le2000\), with no duplicate values and with
  every integer \(1,\ldots,20000\) occurring;
- the increment formulas (1) and (2) for \(1\le t\le50000\);
- the block-separation identity (3) for \(1\le e\le40\);
- the triangular-residue bijection for \(1\le e\le14\) and the
  stay/reflect dichotomy for \(1\le e\le10\);
- the inverse construction for every \(1\le v\le100000\), agreement with a
  brute-force scan over \(b\) at each scale for \(1\le v\le2000\) and selected
  larger values, and the stay/reflect transition formulas (11) and (12) for
  \(1\le v\le20000\);
- the recurrence for all valid \(k\) when \(4\le n\le1000\).

Additional adversarial checks were run separately before packaging: direct
generation through \(n=3000\) found no duplicates and no missing values up to
\(30000\); the inverse recursion was checked for \(v\le200000\); transition
formulas, equality cases \(n_{e-1}=2^{e-1}\), maximal previous \(b_{e-1}\),
and representations with \(k=n\) were exercised; and the recurrence was
checked for all valid \(k\) through \(n=5000\), including
\(n=4,5,8,9,16,17,32,33\). No counterexample or boundary failure was found,
and no change to the statement was needed.

## 7. Novelty checklist

Novelty is stated only as **no proof found in the sources checked**. The
checks were performed before the proof was packaged and repeated before
finishing. All dates below are 2027-01-01.

| Source checked | Check performed | Result |
|---|---|---|
| OEIS entry A349890 | Opened the entry directly and read the comments, formula, example, and program fields. | The permutation statement and recurrence were still labelled as conjectures. No proof was present in the visible fields. |
| OEIS b-file for A349890 | Opened the synthesized b-file directly. | It contained only flattened initial terms, matching the triangle; no proof or additional claim. |
| Cross-referenced OEIS entries A000027, A007583, A000217 | Opened the entries directly. | They supplied the positive integers, the first-column values at powers of two, and triangular numbers respectively. No proof of the A349890 statement was found there. |
| Left to Solve | Searched by `A349890`, by `oeis-a349890`, and within the problem-page path; also inspected the site's OEIS problem-page pattern from a neighbouring entry. | No A349890 entry, accepted proof, attempt, or reduction was found. |
| Zenodo | Searched by identifier and by identifier with triangle/permutation phrases. | No relevant record or proof found. |
| arXiv | Searched by identifier and by identifier with triangle/permutation phrases. | No relevant paper or proof found. |
| SSRN | Searched by identifier and by identifier with triangle/permutation phrases. | No relevant paper or proof found. |
| isitsolved | Searched by identifier. | No relevant result found. |
| Named contributor visible in the entry | Searched the visible named contributor together with `A349890`, and with triangle/permutation/conjecture phrases, looking for a journal or record containing a proof. | Only the OEIS entry itself was relevant; no separate journal or record with a proof was found. The fetched entry rendering collapsed some metadata fields, so this check is limited to the named contributor visible in the program field. |
| Formal Conjectures | Searched by identifier and key phrases. | No relevant statement or proof found. |
| Palomar | Searched by identifier, including within the registry site. | No relevant record found. |
| GitHub | Searched by `A349890` and `oeis-a349890`. | No relevant proof found; returned items concerned other identifiers. |
| Exact values and phrases | Searched distinctive rows and flattened values with and without the identifier, including the row `91, 90, 88, 85, 81, 76, 70, 63, 55, 46, 36`, the opening values, the exact conjecture sentence, and the defining formula. | The OEIS entry and its b-file were the relevant matches. One exact-row match was an unrelated online code output containing the same numbers as part of a different computation; it contained no statement or proof about this triangle. |
| Framing literature | Searched for triangular numbers modulo powers of two and permutation-polynomial formulations. | The triangular-residue bijection modulo \(2^e\) is a known elementary ingredient. No general theorem was found that already contains the full A349890 permutation statement as a special case. |

## 8. Honest size assessment

This is a complete proof of a specific OEIS permutation conjecture, together
with the recurrence stated alongside it. The argument is elementary and
moderately clever rather than deep: it combines the known bijection of
triangular residues modulo powers of two, separation of blocks two apart,
a reflected-case exclusion for adjacent blocks, and a minimal-scale inverse
construction with stay/reflect transitions.

It should not be presented as a major research theorem. Its value is that
it settles the stated conjecture cleanly and explicitly, including an
effective inverse construction: for a target \(v\), increase the scale \(e\)
until \(n_e<2^e\), using the stay/reflect choice for \(b_e\); the resulting
\((n_e,b_e+1)\) is the unique position of \(v\).
