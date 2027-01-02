import itertools, math
from check_generalized import gen_shapes
from classify_small import longest_path

# For pieces with s'>=6, singleton supports may be blocked (bad points).
# Bound B <= (d + b1)/2 where d = token capacity bound, b1 = max tokens
# at bad points (charge vertices nonadjacent except end core pair,
# endpoint capacity 2). Supports of size>=2 use >=2 tokens, singleton
# supports use 1 token at a bad point.

for (mt,it,st) in [(10,1,7),(11,1,9),(12,1,11),(17,2,8),(18,2,10),(19,2,12)]:
    sh=gen_shapes(mt,it)
    worst=0; worst_info=None
    for core,q,mult,adj,leafv in sh:
        points=[v for v in adj if len(adj[v])<=2]
        optD=[]
        for D in itertools.combinations(adj,it):
            removed=set(D)
            for c in D: removed.update(adj[c])
            rest=[v for v in adj if v not in removed]
            if longest_path(adj,rest)<=8: optD.append(set(D))
        bad=[p for p in points if not any(p in D or any(p in adj[c] for c in D) for D in optD)]
        parent={}
        for (i,j),v in leafv.items(): parent[v]=i
        def charge(p): return parent.get(p,p)
        def charge_adj(p,r):
            a,b=charge(p),charge(r)
            if a==b: return False
            if core=='cycle': return abs(a-b)==1 or {a,b}=={0,q-1}
            if abs(a-b)!=1: return False
            if {p,r}=={0,1} or {p,r}=={q-2,q-1}: return False
            return True
        cap={p:(2 if core=='path' and p in (0,q-1) and len(adj[p])==1 else 1) for p in bad}
        # max bad tokens: choose subset of bad points, charge-nonadjacent
        b1=0
        for r in range(len(bad)+1):
            for sub in itertools.combinations(bad,r):
                if any(charge_adj(a,b) for a,b in itertools.combinations(sub,2)): continue
                # endpoint double incompatible with adjacent charge (approx: if sub has end pair, cap1)
                tot=0
                for p in sub:
                    c=cap[p]
                    if c==2 and any(charge_adj(p,r2) or abs(charge(p)-charge(r2))==1 for r2 in sub if r2!=p):
                        c=1
                    tot+=c
                b1=max(b1,tot)
        d=(q//2) if core=='cycle' else (math.ceil(q/2)+2)
        bound=(d+b1)//2
        if bound>worst:
            worst=bound; worst_info=(core,q,mult,bad,d,b1)
    print(f"m={mt} iota={it} s'={st}: shapes={len(sh)} worst B bound={worst} (need <={st-2}) info={worst_info}")
