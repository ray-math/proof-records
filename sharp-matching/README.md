# Sharp matching bounds for completions of triangle-free graphs

**Hoechang Ray Kim** · Preprint v1 · 27 December 2026

[Read the paper (PDF, 17 pages)](sharp-matching.pdf)

[Companion note with proofs](deletion-counts.md) · How many vertices must be deleted if a graph is only a few edges short of the maximum? Which deletion counts can attain the same optimal score?

## Main results

Let $b(G)$ be the minimum number of vertices whose deletion leaves a complete bipartite graph, allowing an empty part. Fix $k\ge 3$. Among triangle-free graphs of the same order and chromatic number at least $k$, suppose $e(G)+b(G)$ is within $K$ of its maximum.

In any triangle-free completion on the same vertices, discarding at most $K$ added edges leaves a matching. The matching can avoid any prescribed minimum deletion set of the completion.

Let $N_k(K)$ be the least order from which this bound is sharp at every order for saturated completions. The paper proves $N_k(K)=2\sqrt K+O_k(1)$ and gives two exact formulas.

- For $K\ge48$, $N_3(K)=4+\lfloor\sqrt{4(K+1)}\rfloor$.
- For $K\ge387$, $N_5(K)=5+N_3(K+53)$.

Sections 9–11 describe the finite checks for the five-color case. Page 16 maps the results to Lean declarations. The local verification used Lean 4.37.1. The public files include the paper and accompanying notes. The Lean development is separate. It has not undergone external peer review. OpenAI Codex assisted with the mathematics, formalization, literature search and writing. No claim of priority is made.

## Citation and license

Hoechang Ray Kim (2026). *Sharp matching bounds for completions of triangle-free graphs*. Preprint, version 1. https://github.com/ray-math/proof-records/tree/main/sharp-matching

© 2026 Hoechang Ray Kim. The paper and its accompanying notes are licensed under [Creative Commons Attribution-NonCommercial 4.0 International (CC BY-NC 4.0)](https://creativecommons.org/licenses/by-nc/4.0/).

PDF SHA-256 `1f660db4f7d7797c37b37ce3afcb698f49f6675f4d0b17c3e4afce3d860cdb85`
