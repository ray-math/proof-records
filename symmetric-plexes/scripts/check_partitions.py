#!/usr/bin/env python3
"""Check the tables printed in symmetric-plexes.tex and build partitions from them.

1. Check conditions (1) and (2) of the paper for every table.
2. Compare the tables with the numerals in the Lean files.
3. Build complete partitions as the paper describes (band, transversals, Lemmas 3 and 4) and count
   rows, columns and symbols from the definition.

The program needs only the Python standard library.
"""
import re
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TEX = (ROOT / "symmetric-plexes.tex").read_text(encoding="utf-8")
LEAN = (ROOT / "lean/ProofLab/SymmPlex/Tables.lean").read_text(encoding="utf-8")
WORD = {r"\alpha": "a", r"\beta": "b", r"\gamma": "g"}


def name(s):
    return "".join(WORD[x] for x in re.findall(r"\\(?:alpha|beta|gamma)", s))


def read_case(text, h):
    def vec(pattern):
        m = re.search(pattern + r"=\((\d(?:,\d)*)\)", text)
        v = [int(x) for x in m[1].split(",")]
        assert len(v) == h
        return v

    case = {"g": vec(r"\sg"), "gi": vec(r"g\^\{-1\}"), "ag": vec(r"a\+g\(a\)"),
            "ae": vec(r"\(a_e\)_\{[^}]*\}"), "a": vec(r"\\alpha(?:=\\beta)?"),
            "b": vec(r"\\beta"), "g_": vec(r"\\gamma"), "D": {}}
    for body in re.findall(r"\\begin\{tabular\}(.*?)\\end\{tabular\}", text, re.S):
        head = re.search(r"D_\{([^}]*)\}", body)
        last = re.findall(r"&\$(\\\w+)\$&\$(\\\w+)'\$", body)[0]
        rows = re.findall(r"\\textit\{(\d)\}&((?:\d&)+\d)\\\\", body)
        assert [int(a) for a, _ in rows] == list(range(h))
        rows = [[int(x) for x in r.split("&")] for _, r in rows]
        omit = [int(x) for x in re.search(r"omit&((?:\d&)+)", body)[1].strip("&").split("&")]
        key = name(head[1])
        assert key == WORD[last[1]] + key[1] + WORD[last[0]]
        case["D"][key] = ([r[:h] for r in rows], [r[h] for r in rows], [r[h + 1] for r in rows], omit)
    return case


def check_case(c, h):
    r, K = h // 2 + 1, range(h)
    f = {"a": c["a"], "b": c["b"], "g": c["g_"]}
    assert sorted(c["g"]) == sorted(c["ag"]) == list(K)
    assert all(c["gi"][c["g"][a]] == a and c["ag"][a] == a ^ c["g"][a] for a in K)
    assert all(c["ag"][c["ae"][e]] == e for e in K)
    if h == 4:
        assert c["a"] == c["b"]
        c["D"]["aga"] = c["D"]["bga"]
    assert set(c["D"]) == {"gab", "abg", "bga", "gag", "aga"}
    for key, (D, z, x, omit) in c["D"].items():
        xi, eta, zeta = (f[k] for k in key)
        assert all(D[a][b] == D[b][a] for a in K for b in K)
        assert z == zeta and x == [xi[c["gi"][a]] for a in K]
        assert omit == [eta[c["ae"][e]] for e in K]
        for a in K:
            full = D[a] + [z[a], x[a]]
            assert all(full.count(i) == 2 for i in range(r))
        for e in K:
            col = [D[a][a ^ e] for a in K]
            assert all(col.count(i) == (0 if i == omit[e] else 2) for i in range(r))


def compare_lean(c, h, d_num, b_num):
    f = {"a": c["a"], "b": c["b"], "g": c["g_"]}
    for s, key in enumerate(("gab", "abg", "bga", "gag", "aga")):
        for a in range(h):
            assert b_num // 8 ** (h * s + a) % 8 == f[key[1]][a]
            for b in range(h):
                assert d_num // 8 ** (h * h * s + h * a + b) % 8 == c["D"][key][0][a][b]


class Group:
    """Product of Z2^k, written as integers with xor, and cyclic groups."""

    def __init__(self, h, *ns):
        self.h, self.ns = h, ns
        self.el = list(product(range(h), *map(range, ns)))

    def add(self, x, y):
        return (x[0] ^ y[0],) + tuple((p + q) % n for p, q, n in zip(x[1:], y[1:], self.ns))


def base(c, h, n):
    """The partition of Proposition 5."""
    f = {"a": c["a"], "b": c["b"], "g": c["g_"]}
    ell = ["a" if t in (0,) or (t >= 3 and t % 2) else "b" if t == 1 else "g" for t in range(n)]
    half = (n + 1) // 2
    out = {}

    def put(key, p, q):
        out.setdefault(key, set()).update({(p, q), (q, p)})

    for t in range(n):
        D = c["D"][ell[t - 1] + ell[t] + ell[(t + 1) % n]][0]
        v = t * half % n
        for a in range(h):
            for b in range(h):
                put(D[a][b], (a, v), (b, v))
            u = (t - 1) * half % n
            put(f[ell[t]][a], (a, u), (c["g"][a], (u + 1) % n))
    for d, s in product(range(1, half), range(h)):
        if (d, s) != (1, 0):
            for a, u in product(range(h), range(n)):
                put((d, s), (a, u), (c["g"][a] ^ s, (u + d) % n))
    return list(out.values())


def odd(parts, H, theta, n):
    """Lemma 3, from H to H x Z_n."""
    half = (n + 1) // 2
    out = [{(x + (u,), y + (u,)) for x, y in P for u in range(n)} for P in parts]
    for d, c in product(range(1, half), H.el):
        s = set()
        for x, u in product(H.el, range(n)):
            p, q = x + (u,), H.add(theta[x], c) + ((u + d) % n,)
            s |= {(p, q), (q, p)}
        out.append(s)
    return out


def klein(parts, H, theta):
    """Lemma 4, from H to H x Z2^2. The new coordinate becomes the top two bits of the first."""
    up = lambda x, v: (x[0] + H.h * v,) + x[1:]
    use = {(i, j): {(up(x, j), up(y, j)) for x, y in P} for i, P in enumerate(parts) for j in range(4)}
    for u in range(4):
        for v in range(u + 1, 4):
            pairs = [k for k in use if k[1] not in (u, v)]
            assert len(pairs) == len(H.el)
            for k, c in zip(pairs, H.el):
                for x in H.el:
                    p, q = up(x, u), up(H.add(theta[x], c), v)
                    use[k] |= {(p, q), (q, p)}
    return list(use.values())


def verify(parts, G):
    order = len(G.el)
    assert 2 * len(parts) == order and sum(map(len, parts)) == order ** 2
    assert len(set().union(*parts)) == order ** 2
    for P in parts:
        assert all((q, p) in P for p, q in P)
        for f in (lambda p, q: p, lambda p, q: q, G.add):
            count = {}
            for p, q in P:
                k = f(p, q)
                count[k] = count.get(k, 0) + 1
            assert len(count) == order and set(count.values()) == {2}


def mapping(c, h, H):
    """The complete mapping g on the 2-part, and the identity on the odd part."""
    g = c["g"]
    return {x: (g[x[0]],) + x[1:] for x in H.el}


def main():
    first, second = TEX.split(r"\textbf{The case $K=\Z_2^3$.}")
    first = first.split(r"\textbf{The case $K=\Z_2^2$.}")[1]
    cases = {4: read_case(first, 4), 8: read_case(second.split(r"\begin{proof}")[0], 8)}
    nums = [int(x) for x in re.findall(r"dig [35] (\d+) ", LEAN)]
    for k, (h, c) in enumerate(cases.items()):
        check_case(c, h)
        compare_lean(c, h, nums[2 * k], nums[2 * k + 1])
        print(f"|K| = {h}: conditions (1) and (2) hold for all tables, and the Lean numerals agree")
        for n in range(3, 24, 2):
            verify(base(c, h, n), Group(h, n))
        print(f"|K| = {h}: complete partitions for n = 3, 5, ..., 23 OK")
    for h, n in ((4, 3), (8, 3), (4, 11)):
        c, H = cases[h], Group(h, n)
        verify(klein(base(c, h, n), H, mapping(c, h, H)), Group(4 * h, n))
        print(f"Lemma 4: |K| = {4 * h}, n = {n} OK")
    for h, n, k in ((4, 3, 3), (4, 11, 3)):
        c, H = cases[h], Group(h, n)
        verify(odd(base(c, h, n), H, mapping(c, h, H), k), Group(h, n, k))
        print(f"Lemma 3: |K| = {h}, Z_{n} x Z_{k} OK")


if __name__ == "__main__":
    main()
