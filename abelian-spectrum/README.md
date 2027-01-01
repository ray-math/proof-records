# Extremal abelian square-free words on four letters

Hoechang Ray Kim · Preprint v1 · 1 January 2027

[Paper (PDF, 9 pages)](abelian-spectrum.pdf) · [TeX](abelian-spectrum.tex) · [Lean proofs](lean/ProofLab/Abelian/) · [Verification guide](#verification)

An abelian square consists of two adjacent nonempty blocks with the same letter counts. For example, `abc|cab` is one. Can a word over four letters avoid all such squares and yet create one wherever we insert a single letter, including at either end?

**Exactly the lengths from 12 onwards work.** For example, `abcdbacbdcba` works at length 12, as reported by [Ter-Saakov and Zhang](https://arxiv.org/abs/2009.10186v1). We answer their Conjecture 4.2 and give an exponential lower bound at every admissible length. Write $A(n)$ for the number of avoiding words, $E(n)$ for the number that are extremal, and $E_b(n)$ for those extremal words in which every insertion creates a square of total length at most $b$. Words are counted with their labels and orientation.

* For $n\ge12$, $E(n)\ge12^{n/108-1}$.
* For $n\ge171$, $E_{30}(n)>0$.
* For $n\ge219$, set $k=\lceil n/109\rceil$. Then $E_{40}(n)\ge12^{k-1}A(k)\ge12^{n/108-1}$.

## What changes at the ends?

The interior uses Keränen's substitution blocks. The first and last blocks can have different lengths and letter counts. Subtracting one common offset from the transformed prefix counts preserves the equation detecting a square. This lets the proof round three cuts back to an abelian square in the input, even if both end blocks were edited. A separate two-block check handles nearby cuts and all insertions.

The author's [earlier fixed-cap note](https://github.com/ray-math/proof-records/tree/2f8843f3aa6799626cc4a5892fb75be314efb682/abelian-extremal) addressed infinitude at lengths $85^m+44$. In that family, inserting `d` after the fourth letter requires a witness of length 38. The new 85-fold transformation gives a bound of 14 on every output. Its proof is independent of the earlier crossing automaton. For a clarification of that earlier note, in its spanning estimate the triangle inequality on the box of radius 10 gives bounds of 3.4 and 4. The tighter bounds 2.8 and 3.3 hold on the invariant box with component bounds 4.5 and 5. Both estimates keep the search inside radius 10.

The paper credits the existing cut criterion, substitutions and circular rigidity results. Its contributions concern linear end edits, the length spectrum and the number of distinct extremal outputs. The literature review cannot establish priority. External peer review is pending. OpenAI Codex assisted in the mathematics, searches, code, formalization, review and writing.

## Verification

The [seven targets](lean/verification/Challenge.lean) use a [standalone specification](lean/Reference017.lean). A square is expressed by concatenating four factors and comparing counts in the middle two. Insertions use every split of the word, including empty parts. The [bridge](lean/ProofLab/Abelian/Bridge.lean) proves equivalence with the indexed prefix tests used in the proofs. The specification was written retrospectively by a separate AI agent with access to the same workspace.

| Paper | Target suffix after `ProofLab.Claims.abelian_` | Proof |
|---|---|---|
| Conjecture 4.2 | `unbounded` | Over a finite alphabet unbounded length is equivalent to infinitude. |
| Theorem 1 | `expansion`, `iteration` | The first target is existential. [explicit_uniform](lean/ProofLab/Abelian/Final.lean) verifies the actual edited transformation. [Iteration](lean/ProofLab/Abelian/Iteration.lean) gives length $2\cdot85^r$ for $r\ge1$. |
| Theorem 2 | `lengths`, `short_lengths` | [Minimum](lean/ProofLab/Abelian/Minimum.lean), [159 witnesses](lean/ProofLab/Abelian/Examples.lean), [induction](lean/ProofLab/Abelian/Spectrum.lean). |
| Theorem 3 | `growth`, `short_growth` | [Distinct outputs](lean/ProofLab/Abelian/CountRow.lean) and [counting](lean/ProofLab/Abelian/Counting.lean). Multiplying by 12 and raising to power 108 clears the fractional exponent. Both inequalities in the chain are targets. |

Lean checks the certificates required by the theorems. It can use different sufficient tests from the paper. For example, Lean separates the two orientations for chosen ends using 16 positions, while the paper tabulates 19-letter prefixes across all templates. The uniform pair checks split the insertions at gap 42 in Lean. Auxiliary enumeration totals and literature claims are outside these seven targets.

With Lean 4.37.1, its matching mathlib cache, Python 3 and GNU sha256sum, run

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 python3 verification/check.py
```

The script builds large certificate modules in sequence to limit memory use. It audits the library for axioms beyond propositional extensionality, classical choice and quotient soundness. It compiles the seven deliberately blank targets in isolation and compares the proof export against them using both con-leche and con-ron. No proof in the library imports the blank targets. The [verification report](lean/verification/report.json) lists all seven names accepted by each tool and the export hashes from one machine. The two tools shared the host and Lean installation. These checks do not certify that a formal statement matches its mathematical interpretation.

### Finite checks and word generator

From this directory run

```sh
python3 scripts/research/check_017_lengths.py
python3 scripts/research/check_017_count.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic scripts/research/audit_017.cpp -o audit
./audit
python3 scripts/research/check_017_lengths.py --word 219
```

The last command generates one word and skips the tests. The C++ program reads the [template tables](notes/) separately. The checks share the short witness list. Lean does independent arithmetic on concrete data, without trusting either program.

## Citation and license

Hoechang Ray Kim. *Extremal abelian square-free words on four letters*. Preprint v1, 1 January 2027.

PDF SHA-256 `f7ce920ec2198541738c2de8f61fadc8c216ec59180375f37ce58a33107475fe`

© 2027 Hoechang Ray Kim. The PDF, TeX and accompanying mathematical text are licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/). The code and verification records use the repository's [MIT license](../LICENSE).
