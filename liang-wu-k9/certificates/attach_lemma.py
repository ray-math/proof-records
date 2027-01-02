import itertools, sys
sys.path.insert(0,'/tmp')
from fast_iota import has_P9
from gadget_s1 import H_edges

def adj_mask(n,edges):
    adj=[0]*n
    for a,b in edges:
        adj[a]|=1<<b; adj[b]|=1<<a
    return adj

def noP9_after(n,edges,picks,extra_removed=()):
    adj=adj_mask(n,edges)
    removed=0
    for d in picks: removed|=adj[d]|(1<<d)
    for v in extra_removed: removed|=1<<v
    return not has_P9(adj, ((1<<n)-1)&~removed)

for kind in ['C13','C12+']:
    n,e=H_edges(kind)
    # L4 optimal containing z
    bad=[]
    for z in range(n):
        if not any(noP9_after(n,e,[z,d]) for d in range(n) if d!=z): bad.append(z)
    print(kind,'L4 optimal containing z bad',bad)
    # L1 H-x saving
    bad=[]
    for x in range(n):
        if not any(noP9_after(n,e,[d],extra_removed=[x]) for d in range(n) if d!=x): bad.append(x)
    print(kind,'L1 H-x one pick bad',bad)
    # L2 H-N[x] one pick (picks x,d)
    bad=[]
    for x in range(n):
        if not any(noP9_after(n,e,[x,d]) for d in range(n) if d!=x): bad.append(x)
    print(kind,'L2 picks x,d bad',bad)
    # L3 pendant at y, pick a deletes x (extra_removed x, pendant vertex13 attached y), one pick d in H
    bad=[]
    for x in range(n):
        for y in range(n):
            ok=False
            for d in range(n):
                if d==x: continue
                # graph H + pendant13-y, picks=[d], extra_removed=[x] (a pick removes v,x; pendant b remains)
                if noP9_after(n+1,e+[(y,13)],[d],extra_removed=[x]):
                    ok=True; break
            if not ok: bad.append((x,y))
    print(kind,'L3 pendant bad count',len(bad),bad[:20])
    # L3b x-pick variant: picks x,d in H+path2 at y (vertices13-14-y, 13=v,14=b; x pick removes a not in graph)
    bad=[]
    for x in range(n):
        for y in range(n):
            ok=False
            for d in range(n):
                if d==x: continue
                if noP9_after(n+2,e+[(y,14),(14,13)],[x,d]):
                    ok=True; break
            if not ok: bad.append((x,y))
    print(kind,'L3b x-pick path2 bad count',len(bad),bad[:20])
    # L5 two pendants at y,z, pick a deletes x, one pick d (s1 B construction form)
    bad=[]
    for x in range(n):
        for y in range(n):
            for z in range(n):
                ok=False
                for d in range(n):
                    if d==x: continue
                    if noP9_after(n+2,e+[(y,13),(z,14)],[d],extra_removed=[x]):
                        ok=True; break
                if not ok: bad.append((x,y,z))
    print(kind,'L5 two pendants bad count',len(bad),bad[:20])
