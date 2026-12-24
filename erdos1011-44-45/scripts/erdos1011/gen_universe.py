#!/usr/bin/env python3
"""Generate Lean universe pricing data files for Erdos #1011 n=44,45.

For each spec (s, ell, q, config edges or None, suffix, hit kind):
  ProofLab/Erdos1011U{s}L{ell}{suffix}Common.lean
  ProofLab/Erdos1011U{s}L{ell}{suffix}Batch{i}.lean   (completeness)
  ProofLab/Erdos1011U{s}L{ell}{suffix}Complete.lean   (assembly + hit)

Universe U0 = independent sets of C_ell + isolated exterior.
Prices are per (|R|,|J|) size.  For a direct spec (config=None)
prices minimise the worst universe row and bad=[].
For a hit spec, prices minimise the bad-row count subject to the
config universe (C_ell + config edges) rows meeting the bound;
bad = universe rows above the bound, with contribution data.
Hit kinds: 'pair' (one exterior edge, any position),
'mask{k}' (at least k exterior edges, mask over exterior pairs).
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import pricing45 as p

REPO = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..')
PROOFLAB = os.path.join(REPO, 'ProofLab')


def w(m):
    return bin(m).count('1')


def univ(s, ell, extra=()):
    E = [(i, (i + 1) % ell) for i in range(ell)] + list(extra)
    return p.indep(s, E)


def row_data(s, U):
    rows = {}
    for J in U:
        rest = [v for v in range(s) if not J >> v & 1]
        for k in range(len(rest) + 1):
            for extra in itertools.combinations(rest, k):
                R = J
                for v in extra:
                    R |= 1 << v
                rows.setdefault((w(R), w(J)), []).append((R, J))
    return rows


_cache = {}


def vals_for(s, U, lst, a, b):
    key = (s, tuple(U), tuple(lst))
    if key not in _cache:
        Uarr = np.array(U, dtype=np.int64)
        sizes = np.array([w(m) for m in U], dtype=np.int64)
        Rarr = np.array([R for R, J in lst], dtype=np.int64)
        Jarr = np.array([J for R, J in lst], dtype=np.int64)
        out = Rarr & ~Jarr
        u = p.POPCOUNT[out[:, None] & Uarr[None, :]]
        v = ((Uarr[None, :] & Jarr[:, None]) != 0).astype(np.int64)
        meet = (Uarr[None, :] & Rarr[:, None]) != 0
        _cache[key] = (sizes, u, v, meet, p.POPCOUNT[Jarr],
                       p.POPCOUNT[out])
    sizes, u, v, meet, js, os_ = _cache[key]
    excess = np.maximum(0, 2 * sizes[None, :] - a * u - b * v)
    excess = np.where(meet, excess, 0)
    return js * (b + a * os_) + excess.sum(axis=1)


def bound(s, q, rs):
    return 2 * q + 1 if rs == s else 2 * q + 3


def choose_prices(s, ell, q, config, cap=None):
    U0 = univ(s, ell)
    if cap is not None:
        U0 = [m for m in U0 if w(m) <= cap]
    rows0 = row_data(s, U0)
    alpha = max(w(m) for m in U0)
    cand = p.candidate_prices(s, alpha)
    if config is None:
        Uc, rowsc = U0, rows0
    else:
        Uc = univ(s, ell, config)
        if cap is not None:
            Uc = [m for m in Uc if w(m) <= cap]
        rowsc = row_data(s, Uc)
    prices = {}
    for (rs, js), lst in sorted(rows0.items()):
        bd = bound(s, q, rs)
        lstc = rowsc.get((rs, js), [])
        pairs = cand.get((rs, js), [(4, 10)])
        pairs = sorted(set((a + da, b + db) for a, b in pairs
                           for da in range(-2, 3) for db in range(-4, 5)
                           if a + da >= 0 and b + db >= 0))
        best = None
        for a, b in pairs:
            if lstc and int(vals_for(s, Uc, lstc, a, b).max()) > bd:
                continue
            v0 = vals_for(s, U0, lst, a, b)
            if config is None:
                key = (int(v0.max()),)
            else:
                key = (int((v0 > bd).sum()), int(v0.max()) - bd)
            if best is None or key < best[0]:
                best = (key, a, b)
        assert best is not None, (s, ell, q, config, rs, js)
        prices[(rs, js)] = best[1:]
    return U0, prices


def bad_rows(s, U0, prices, q):
    rows = row_data(s, U0)
    bad = []
    for (rs, js), lst in sorted(rows.items()):
        a, b = prices[(rs, js)]
        v = vals_for(s, U0, lst, a, b)
        bd = bound(s, q, rs)
        for (R, J), val in zip(lst, v):
            if val > bd:
                contrib = []
                out = R & ~J
                for I in U0:
                    if I & R:
                        c = max(0, 2 * w(I) - a * w(I & out)
                                - (b if I & J else 0))
                        if c > 0:
                            contrib.append((I, c))
                bad.append((R, J, int(val), contrib))
    return bad


def fmt_list(xs, per=12, indent='   '):
    lines = []
    for i in range(0, len(xs), per):
        lines.append(indent + ', '.join(str(x) for x in xs[i:i + per]))
    return ',\n'.join(lines)


def gen(spec):
    s, ell, q, config, suffix, hit = spec[:6]
    cap = spec[6] if len(spec) > 6 else None
    name = f'U{s}L{ell}{suffix}'
    U0, prices = choose_prices(s, ell, q, config, cap)
    bad = bad_rows(s, U0, prices, q) if config is not None else []
    if config is None:
        # verify direct bound
        rows = row_data(s, U0)
        for (rs, js), lst in rows.items():
            a, b = prices[(rs, js)]
            assert int(vals_for(s, U0, lst, a, b).max()) <= bound(s, q, rs), \
                (name, rs, js)
    alpha = cap if cap is not None else max(w(m) for m in U0)
    Ubinom = [m for m in range(1, 1 << s) if w(m) <= alpha]
    classes = []
    # all size classes, including js > alpha (no universe row, but the
    # binomial theorem in Common quantifies over them)
    for rs in range(s + 1):
        for js in range(1, rs + 1):
            a, b = prices.get((rs, js), (0, 0))
            bv = int(vals_for(s, Ubinom,
                              [((1 << rs) - 1, (1 << js) - 1)],
                              a, b)[0])
            if bv > bound(s, q, rs):
                classes.append((rs, js))
    codes = [i * 32 + 2 * w(i) for i in U0]
    costs = [0] * ((s + 1) * (s + 1))
    for (rs, js), (a, b) in prices.items():
        assert a < 16 and b < 16
        costs[(s + 1) * rs + js] = 16 * a + b
    edges = [(i, (i + 1) % ell) for i in range(ell)]
    bad_pairs = [(R, J) for R, J, _, _ in bad]
    print(f"{name}: |U|={len(U0)} bad={len(bad)} alpha={alpha} "
          f"classes={len(classes)}", flush=True)

    ext_pairs_def = ''
    if isinstance(hit, tuple) and hit[0] in ('assign', 'assignDisjoint'):
        ext_pairs_def = f'''
/-- 배정 허용 마스크 목록. -/
def erdos1011Opts{name} : List Nat :=
  {hit[1]}
'''
    if isinstance(hit, str) and hit.startswith('mask'):
        if hit.endswith('tri'):
            pairs = [(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(2,5),(2,6),
                     (2,7),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),
                     (5,7),(6,7)]
        else:
            pairs = list(itertools.combinations(range(ell, s), 2))
        ext_pairs_def = f'''
/-- 외곽 간선 쌍 목록. -/
def erdos1011ExtPairs{name} : List (Nat × Nat) :=
  {pairs}
'''
    common = f"""import ProofLab.Erdos1011Universe

/- Erdős #1011, s={s}, ℓ={ell} universe 가격 데이터 (생성 파일,
scripts/erdos1011/gen_universe.py). q={q}
{'' if config is None else f'구성 간선 {config} hit용, 나쁜 행 {len(bad)}개.'} -/

/-- universe 간선: C{ell}뿐. -/
def erdos1011Edges{name} : List (Nat × Nat) :=
  {edges}

/-- universe 독립집합 마스크 {len(U0)}개 (리터럴). -/
def erdos1011Univ{name} : List Nat :=
  [{fmt_list(U0)}]

/-- 지지집합 코드 목록: 코드 = i*32 + 2|i|. -/
def erdos1011Codes{name} : List Nat :=
  [{fmt_list(codes)}]

/-- 크기별 가격표 ({s+1}*|R|+|J| 인덱스, 값은 16a+b). -/
def erdos1011Costs{name} : Array Nat :=
  #[{fmt_list(costs, per=s+1)}]

def erdos1011Prices{name} (r k : Nat) : Nat × Nat :=
  let p := erdos1011Costs{name}[{s+1} * r + k]?.getD 0
  (p / 16, p % 16)

/-- 나쁜 행 목록. -/
def erdos1011Bad{name} : List (Nat × Nat) :=
  [{fmt_list(bad_pairs, per=6)}]

/-- 나쁜 행 데이터: (R, J, 행 값, 기여분 목록). -/
def erdos1011BadData{name} :
    List (Nat × Nat × Nat × List (Nat × Nat)) :=
  [{fmt_list([(R, J, val, contrib) for R, J, val, contrib in bad], per=2)}]

{ext_pairs_def}
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ{name}_eq :
    erdos1011Univ{name} =
      {'(erdos1011IndepMasks ' + str(s) + ' erdos1011Edges' + name + ').filter' if cap is not None else 'erdos1011IndepMasks ' + str(s) + ' erdos1011Edges' + name}
      {'(fun i => decide (erdos1011Weight16 i ≤ ' + str(cap) + '))' if cap is not None else ''} := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_codes{name}_eq :
    erdos1011Codes{name} =
      erdos1011Univ{name}.map
        (fun i => i * 32 + 2 * erdos1011Weight16 i) := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ{name}_lt_check :
    erdos1011Univ{name}.all (fun i => decide (i < 1024)) = true := by
  decide +kernel

theorem erdos1011_univ{name}_lt {{i : Nat}}
    (hi : i ∈ erdos1011Univ{name}) : i < 1024 :=
  of_decide_eq_true
    (erdos1011_all_true erdos1011_univ{name}_lt_check hi)

/-- 검사 대상 크기 등급 (이항 bound가 부족한 등급). -/
def erdos1011Classes{name} : List (Nat × Nat) :=
  {classes}

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_binom{name} :
    ∀ rs js : Fin {s+1}, 1 ≤ js.val → js.val ≤ rs.val →
      (rs.val, js.val) ∉ erdos1011Classes{name} →
      Erdos1011.Packing.Uniform.binomialRow {s} {alpha} rs.val js.val
        (erdos1011Prices{name} rs.val js.val).1
        (erdos1011Prices{name} rs.val js.val).2 ≤
        erdos1011BoundSize {s} {q} rs.val := by
  intro rs js h1 h2 h3
  rw [erdos1011_binomialRow_eq_fast]
  fin_cases rs <;> fin_cases js <;> revert h1 h2 h3 <;> decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ{name}_nodup_check :
    erdos1011Univ{name}.Nodup := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ{name}_alpha_check :
    erdos1011Univ{name}.all
      (fun i => decide (erdos1011Weight16 i ≤ {alpha} ∧ i ≠ 0)) =
      true := by
  decide +kernel

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_badData{name}_eq :
    erdos1011BadData{name} =
      erdos1011BadDataOf erdos1011Univ{name}
        erdos1011Prices{name} erdos1011Bad{name} := by
  decide +kernel
"""
    with open(os.path.join(PROOFLAB, f'Erdos1011{name}Common.lean'),
              'w') as f:
        f.write(common)

    # completeness batches: split r range by estimated cost
    # cost(r) ~ (#j in U0 with j subset r) * |U0|
    class_set = set(classes)
    costs_r = []
    for r in range(2 ** s):
        cnt = sum(1 for j in U0
                  if j & r == j and (w(r), w(j)) in class_set)
        costs_r.append(cnt * len(U0) + len(U0))
    total = sum(costs_r)
    nbatches = max(4, min(32, total // 400000 + 1))
    target = total / nbatches
    batches = []
    lo, acc = 0, 0
    for r in range(2 ** s):
        acc += costs_r[r]
        if acc >= target and r + 1 < 2 ** s:
            batches.append((lo, r + 1 - lo))
            lo, acc = r + 1, 0
    batches.append((lo, 2 ** s - lo))
    for idx, (lo, count) in enumerate(batches):
        with open(os.path.join(PROOFLAB,
                               f'Erdos1011{name}Batch{idx}.lean'), 'w') as f:
            f.write(f"""import ProofLab.Erdos1011{name}Common

/- s={s}, ℓ={ell} universe 완전성 배치 {idx+1}/{len(batches)}
(r 구간 {lo}..{lo+count-1}). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_univ{name}_complete_{lo} :
    erdos1011CheckUnivRange erdos1011Univ{name} erdos1011Codes{name}
      erdos1011Prices{name} {s} {q} erdos1011Classes{name}
      erdos1011Bad{name}
      {lo} {count} = true := by
  decide +kernel
""")
    # assembly
    imports = '\n'.join(
        f'import ProofLab.Erdos1011{name}Batch{i}'
        for i in range(len(batches)))
    cases = ' ∨\n      '.join(
        f'({lo} ≤ r ∧ r < {lo}+{count})' for lo, count in batches)
    rcases = ' | '.join(['h'] * len(batches))
    applies = '\n'.join(
        f'  · exact erdos1011_complete_of_univCheck '
        f'erdos1011_codes{name}_eq\n'
        f'      (fun i hi => erdos1011_univ{name}_lt hi)\n'
        f'      erdos1011_univ{name}_complete_{lo} h (by omega) hj hjr'
        for lo, count in batches)
    hit_thm = ''
    if hit == 'pair':
        hit_thm = f"""
set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
/-- 외곽 간선 하나가 있으면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hit{name}_pair :
    ∀ x y : Fin {s}, {ell} ≤ x.val → x.val < y.val →
      erdos1011HitDataCheck erdos1011BadData{name} {s} {q}
        [(x.val, y.val)] = true := by
  decide +kernel
"""
    elif isinstance(hit, tuple) and hit[0] in ('assign', 'assignDisjoint'):
        opts, threshold = hit[1], hit[2]
        ext_count = s - ell
        ncode = len(opts) ** ext_count
        hbatch = 8192
        hranges = [(lo, min(hbatch, ncode - lo))
                   for lo in range(0, ncode, hbatch)]
        for idx, (lo, count) in enumerate(hranges):
            with open(os.path.join(
                    PROOFLAB, f'Erdos1011{name}HitBatch{idx}.lean'),
                    'w') as f:
                f.write(f"""import ProofLab.Erdos1011{name}Common

/- s={s}, ℓ={ell} hit 배정 배치 {idx+1}/{len(hranges)}
(코드 구간 {lo}..{lo+count-1}). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hit{name}_assign_{lo} :
    {'erdos1011CheckAssignDisjointRange' if hit[0] == 'assignDisjoint' else 'erdos1011CheckAssignRange'}
      erdos1011BadData{name} {s} {q}
      erdos1011Opts{name} {ell} {ext_count} {threshold} {lo} {count} = true := by
  decide +kernel
""")
        imports += '\n' + '\n'.join(
            f'import ProofLab.Erdos1011{name}HitBatch{i}'
            for i in range(len(hranges)))
        hcases = ' ∨\n      '.join(
            f'({lo} ≤ code ∧ code < {lo}+{count})'
            for lo, count in hranges)
        hrcases = ' | '.join(['h'] * len(hranges))
        happlies = '\n'.join(
            f'  · exact erdos1011_hit_of_assignDisjointCheck '
            f'erdos1011_hit{name}_assign_{lo} h hk hdisj'
            if hit[0] == 'assignDisjoint' else
            f'  · exact erdos1011_hit_of_assignCheck '
            f'erdos1011_hit{name}_assign_{lo} h hk'
            for lo, count in hranges)
        hit_thm = f"""
/-- 교차 간선이 {threshold}개 이상인 배정은 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hit{name}_assign {{code : Nat}}
    (hm : code < {ncode})
    (hk : {threshold} ≤ erdos1011AssignWeight erdos1011Opts{name}
      {ext_count} code)
    {'(hdisj : erdos1011AssignHasDisjoint erdos1011Opts' + name + ' ' + str(ext_count) + ' code = true)' if hit[0] == 'assignDisjoint' else ''} :
    erdos1011HitDataCheck erdos1011BadData{name} {s} {q}
      (erdos1011AssignEdges erdos1011Opts{name} {ell} {ext_count}
        code) = true := by
  have hcases : {hcases} := by omega
  rcases hcases with {hrcases}
{happlies}
"""
    elif isinstance(hit, str) and hit.startswith('mask'):
        tri = hit.endswith('tri')
        k = int(hit[4:-3] if tri else hit[4:])
        if tri:
            pairs = [(0,5),(0,6),(0,7),(1,5),(1,6),(1,7),(2,5),(2,6),
                     (2,7),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),
                     (5,7),(6,7)]
        else:
            pairs = list(itertools.combinations(range(ell, s), 2))
        nmask = 2 ** len(pairs)
        # hit batches by mask range, cost ~ masks * bad * contrib
        contrib_len = (sum(len(c) for _, _, _, c in bad) / max(1, len(bad)))
        per_mask = max(1, int(len(bad) * contrib_len))
        hbatch = 16384 if tri else max(16, min(256, 2000000 // per_mask))
        hranges = [(lo, min(hbatch, nmask - lo))
                   for lo in range(0, nmask, hbatch)]
        for idx, (lo, count) in enumerate(hranges):
            with open(os.path.join(
                    PROOFLAB, f'Erdos1011{name}HitBatch{idx}.lean'),
                    'w') as f:
                f.write(f"""import ProofLab.Erdos1011{name}Common
{'import ProofLab.Erdos1011Pricing8JunctionCommon' if tri else ''}

/- s={s}, ℓ={ell} hit 마스크 배치 {idx+1}/{len(hranges)}
(마스크 구간 {lo}..{lo+count-1}). -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0 in
theorem erdos1011_hit{name}_mask_{lo} :
    {'erdos1011CheckHitMaskTriRange' if tri else 'erdos1011CheckHitMaskRange'}
      erdos1011BadData{name} {s} {q}
      erdos1011ExtPairs{name} {'erdos1011TriangleFree8' if tri else ''} {k} {lo} {count} = true := by
  decide +kernel
""")
        imports += '\n' + '\n'.join(
            f'import ProofLab.Erdos1011{name}HitBatch{i}'
            for i in range(len(hranges)))
        hcases = ' ∨\n      '.join(
            f'({lo} ≤ m ∧ m < {lo}+{count})' for lo, count in hranges)
        hrcases = ' | '.join(['h'] * len(hranges))
        happlies = '\n'.join(
            f'  · exact erdos1011_hit_of_maskTriCheck '
            f'erdos1011_hit{name}_mask_{lo} h hk htri'
            if tri else
            f'  · exact erdos1011_hit_of_maskCheck '
            f'erdos1011_hit{name}_mask_{lo} h hk'
            for lo, count in hranges)
        hit_thm = f"""
/-- 외곽 간선이 {k}개 이상이면 나쁜 행이 전부 hit된다. -/
theorem erdos1011_hit{name}_mask {{m : Nat}} (hm : m < {nmask})
    (hk : {'erdos1011Popcount18 m = ' + str(k) if tri else str(k) + ' ≤ erdos1011Weight16 m'})
    {'(htri : erdos1011TriangleFree8 m = true)' if tri else ''} :
    erdos1011HitDataCheck erdos1011BadData{name} {s} {q}
      (erdos1011EdgesOfMask erdos1011ExtPairs{name} m) = true := by
  have hcases : {hcases} := by omega
  rcases hcases with {hrcases}
{happlies}
"""
    complete = f"""{imports}
{'import ProofLab.Erdos1011Pricing8JunctionCommon' if isinstance(hit, str) and hit.endswith('tri') else ''}

/- s={s}, ℓ={ell} universe 완전성 조립 + hit 검사 (생성 파일). -/

theorem erdos1011_complete{name} {{r j : Nat}} (hr : r < {2 ** s})
    (hj : j ∈ erdos1011Univ{name}) (hjr : j &&& r = j) :
    (erdos1011Weight16 r, erdos1011Weight16 j) ∉
        erdos1011Classes{name} ∨
    (r, j) ∈ erdos1011Bad{name} ∨
      erdos1011Row erdos1011Univ{name} r j
        (erdos1011Prices{name} (erdos1011Weight16 r)
          (erdos1011Weight16 j)).1
        (erdos1011Prices{name} (erdos1011Weight16 r)
          (erdos1011Weight16 j)).2 ≤
        erdos1011Bound {s} {q} r := by
  have hcases : {cases} := by omega
  rcases hcases with {rcases}
{applies}
{hit_thm}
#print axioms erdos1011_complete{name}
"""
    with open(os.path.join(PROOFLAB, f'Erdos1011{name}Complete.lean'),
              'w') as f:
        f.write(complete)
    print(f"{name}: {len(batches)} batches, total cost {total}",
          flush=True)
    return name


SPECS = [
    # direct universes
    (8, 7, 30, None, '', None),
    (9, 7, 43, None, '', None),
    (9, 9, 39, None, '', None),
    (10, 7, 59, None, '', None),
    (10, 9, 55, None, '', None),
    (10, 5, 63, None, '', None),
    # one exterior edge
    (9, 5, 44, [(5, 6)], 'Ext', 'pair'),
    (10, 5, 60, [(5, 6)], 'Ext', 'pair'),
    (9, 7, 40, [(7, 8)], 'Ext', 'pair'),
    (10, 7, 56, [(7, 8)], 'Ext', 'pair'),
    # k exterior edges (s=10, ell=5)
    (10, 5, 59, [(5, 6), (6, 7), (7, 8)], 'Ext3', 'mask3'),
    (10, 5, 58, [(5, 6), (6, 7), (7, 8), (8, 9)], 'Ext4', 'mask4'),
    (10, 5, 56, [(5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)],
     'Ext6', 'mask6'),
    (8, 5, 33, None, '', None),
    (9, 5, 47, None, '', None),
    # s=8, ell=5 model pricing (n=44: e=10 q32, e=11 q31 two tables)
    (8, 5, 32, [(0, 5), (2, 5), (0, 6), (2, 6), (0, 7)],
     'Q32', 'mask5tri'),
    (8, 5, 31, [(0, 5), (0, 6), (0, 7), (2, 5), (2, 6), (2, 7)],
     'Q31A', None),
    (8, 5, 31, [(0, 5), (0, 6), (1, 7), (2, 5), (2, 6), (3, 7)],
     'Q31B', None),
]

SPECS += [
    # n=44 hard subcases (s=10): assignment hit
    (10, 7, 58, [(0,7),(2,7),(4,7),(0,8),(2,8),(4,8),(0,9),(2,9),(4,9)],
     'Q58', ('assign',
             [m for m in range(128)
              if not any(m >> i & 1 and m >> (i + 1) % 7 & 1
                         for i in range(7))], 9)),
    (10, 5, 62, [(0,5),(2,5),(0,6),(2,6),(0,7),(2,7),(0,8),(2,8),
                 (0,9),(2,9)],
     'Q62', ('assign',
             [m for m in range(32)
              if not any(m >> i & 1 and m >> (i + 1) % 5 & 1
                         for i in range(5))], 10)),
    (10, 5, 57, [(0,5),(0,6),(2,6),(0,7),(2,7),(1,8),(3,8),(1,9),
                 (3,9),(5,8),(5,9),(6,8),(6,9),(7,8),(7,9)],
     'Q57', ('assignDisjoint',
             [m for m in range(32)
              if not any(m >> i & 1 and m >> (i + 1) % 5 & 1
                         for i in range(5))], 10), 5),
]

if __name__ == '__main__':
    wanted = sys.argv[1:]
    for spec in SPECS:
        name = f'U{spec[0]}L{spec[1]}{spec[4]}'
        if wanted and name not in wanted:
            continue
        gen(spec)
