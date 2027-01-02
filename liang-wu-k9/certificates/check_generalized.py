import itertools
from classify_small import longest_path, iota_graph

# Generalized base pieces: core path/cycle, leaf multiplicity <=1 internal,
# <=2 at path endpoints; degree<=3 and r_P<=5 at degree-3 vertices.
# Triangle-core defect pieces have m<=6 (README argument), not here.

def build_gen(core,q,leafmult):
    adj={i:set() for i in range(q)}
    def add(a,b):
        adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    rng=range(q) if core=='cycle' else range(q-1)
    for i in rng: add(i,(i+1)%q)
    leafv={}  # (core,idx)->vertex
    nxt=q
    for i,c in enumerate(leafmult):
        for j in range(c):
            adj[nxt]=set(); add(i,nxt); leafv[(i,j)]=nxt; nxt+=1
    return adj,leafv

def canonical(core,q,mult):
    cands=[tuple(mult)]
    if core=='path':
        cands.append(tuple(reversed(mult)))
    else:
        for r in range(q):
            cands.append(tuple(mult[(i+r)%q] for i in range(q)))
            cands.append(tuple(mult[(r-i)%q] for i in range(q)))
    return tuple(mult)==min(cands)

def gen_shapes(mt,it):
    out=[]
    for core in ['cycle','path']:
        for q in range(1,mt+2):
            L=mt-(q if core=='cycle' else q-1)
            if L<0: continue
            # leaf multiplicity assignments sum L
            caps=[1]*q
            if core=='path' and q>=2:
                caps[0]=2; caps[q-1]=2
            if core=='path' and q==1:
                caps=[3]
            def rec(i,rem,cur):
                if i==q:
                    if rem==0: yield tuple(cur)
                    return
                for c in range(min(caps[i],rem)+1):
                    cur.append(c); yield from rec(i+1,rem-c,cur); cur.pop()
            for mult in rec(0,L,[]):
                if not canonical(core,q,mult): continue
                adj,leafv=build_gen(core,q,mult)
                if any(len(adj[v])>3 for v in adj): continue
                ok=True
                for v in adj:
                    if len(adj[v])==3:
                        r=3+sum(len(adj[w])-1 for w in adj[v])
                        if r>5: ok=False
                if not ok: continue
                k,_=iota_graph(adj,4)
                if k!=it: continue
                out.append((core,q,mult,adj,leafv))
    return out

def analyze(mt,it,st):
    sh=gen_shapes(mt,it)
    print(f"\n=== generalized m={mt} iota={it} s'={st}: shapes={len(sh)}")
    K=st-1
    pack_shapes=[]; worst_ns=0; ns_fail_shapes=0; worst_pend=0
    for core,q,mult,adj,leafv in sh:
        points=[v for v in adj if len(adj[v])<=2]
        # optimal D sets
        optD=[]
        for D in itertools.combinations(adj,it):
            removed=set(D)
            for c in D: removed.update(adj[c])
            rest=[v for v in adj if v not in removed]
            if longest_path(adj,rest)<=8: optD.append(set(D))
        def covered(sup):
            return any(all(p in D or any(p in adj[c] for c in D) for p in sup) for D in optD)
        sups=[]
        for r in (1,2,3):
            for sup in itertools.combinations(points,r):
                if any(b in adj[a] for a,b in itertools.combinations(sup,2)): continue
                if not covered(sup): sups.append(sup)
        # packing K point-disjoint supports (endpoint sharing checked separately in README;
        # here also allow sharing a degree-1 core endpoint point twice)
        cap={p:(2 if core=='path' and p in (0,q-1) and len(adj[p])==1 else 1) for p in points}
        sol=[None]
        sups2=[s for s in sups if len(s)>=2] if it>=1 and st<=6 else sups
        # charge vertex of a point: core point -> itself, leaf point -> parent
        parent={}
        for (i,j),v in leafv.items(): parent[v]=i
        def charge(p): return parent.get(p,p)
        def charge_adj(p,r):
            a,b=charge(p),charge(r)
            if a==b: return False
            if core=='cycle': return abs(a-b)==1 or {a,b}=={0,q-1}
            if abs(a-b)!=1: return False
            # exact end exception: core points (0,1) or (q-2,q-1) only
            if {p,r}=={0,1} or {p,r}=={q-2,q-1}: return False
            return True
        def rec(i,used,pack):
            if sol[0] is not None: return
            if len(pack)>=K:
                sol[0]=list(pack); return
            if i>=len(sups2): return
            sup=sups2[i]; ok=True
            for p in sup:
                if used.get(p,0)>=cap[p]: ok=False
                for r in used:
                    if r!=p and r in adj[p]: ok=False
                    if charge_adj(p,r): ok=False
            # charge adjacency within support
            for a,b in itertools.combinations(sup,2):
                if charge_adj(a,b): ok=False
            if ok:
                for p in sup: used[p]=used.get(p,0)+1
                pack.append(sup); rec(i+1,used,pack); pack.pop()
                for p in sup:
                    used[p]-=1
                    if used[p]==0: del used[p]
                if sol[0] is not None: return
            rec(i+1,used,pack)
        rec(0,{},[])
        if sol[0] is not None:
            pack_shapes.append((core,q,mult,sol[0]))
        # pendant cost
        for z in points:
            adj2={v:set(ws) for v,ws in adj.items()}; nxt=max(adj2)+1
            adj2[nxt]={z}; adj2[z].add(nxt)
            k,_=iota_graph(adj2,4); worst_pend=max(worst_pend,k)
        # neighbor-save worst over blocked supports size>=2
        shape_worst=0
        for sup in sups:
            if len(sup)<2: continue
            best=99
            for x in sup:
                adj2={v:set(ws) for v,ws in adj.items() if v!=x}
                for v in adj2: adj2[v].discard(x)
                nxt=(max(adj2)+1) if adj2 else 0
                for y in sup:
                    if y==x: continue
                    adj2[nxt]={y}; adj2[y].add(nxt); nxt+=1
                k,_=iota_graph(adj2,3); best=min(best,k)
            shape_worst=max(shape_worst,best)
        worst_ns=max(worst_ns,shape_worst)
        if shape_worst>it-1: ns_fail_shapes+=1
    print(' shapes with packing>=s-1:',len(pack_shapes))
    for f in pack_shapes[:10]: print('  ',f)
    print(' worst pendant iota:',worst_pend,'worst neighbor-save iota:',worst_ns,
          'shapes where some support neighbor-save fails:',ns_fail_shapes)

if __name__=='__main__':
    for args in [(8,1,3),(9,1,5),(14,2,2),(15,2,4),(16,2,6)]:
        analyze(*args)
