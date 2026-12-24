"""Exact k-colourability: false-twin quotient + DSATUR with domain propagation."""
import sys
sys.setrecursionlimit(10000)
_POP=[bin(i).count('1') for i in range(256)]

def twin_quotient(adj):
    """Merge false twins (non-adjacent, identical neighbourhood).
    Colourability preserved: a false twin can always be recoloured
    to its twin's colour. Returns quotient adjacency masks."""
    groups={}
    for v in range(len(adj)):
        groups.setdefault(adj[v],[]).append(v)
    reps=[g[0] for g in groups.values()]
    rep_of={}
    for gi,g in enumerate(groups.values()):
        for v in g: rep_of[v]=gi
    q=[0]*len(reps)
    for i,r in enumerate(reps):
        nb=adj[r]
        while nb:
            lsb=nb & -nb; u=lsb.bit_length()-1; nb^=lsb
            j=rep_of[u]
            if j!=i: q[i]|=1<<j
    return q

def colorable_fast(adj, k=4, node_limit=None):
    """Exact. Returns True/False, or None if node_limit exceeded."""
    adj=twin_quotient(adj)
    n=len(adj)
    nbrs=[[j for j in range(n) if (adj[i]>>j)&1] for i in range(n)]
    deg=[len(x) for x in nbrs]
    nodes=[0]
    full=(1<<k)-1
    def rec(dom, assigned):
        nodes[0]+=1
        if node_limit and nodes[0]>node_limit:
            raise TimeoutError
        best=-1; bestsize=99; bestdeg=-1
        for v in range(n):
            if (assigned>>v)&1: continue
            s=_POP[dom[v]]
            if s==0: return False
            if s<bestsize or (s==bestsize and deg[v]>bestdeg):
                best=v; bestsize=s; bestdeg=deg[v]
                if s==1: break
        if best==-1:
            return True
        v=best
        d=dom[v] if assigned else 1  # symmetry breaking
        while d:
            lsb=d & -d; c=lsb.bit_length()-1; d^=lsb
            newdom=list(dom); newdom[v]=1<<c; ok=True
            for u in nbrs[v]:
                if not (assigned>>u)&1:
                    newdom[u] &= ~(1<<c)
                    if newdom[u]==0: ok=False; break
            if ok and rec(tuple(newdom), assigned|(1<<v)):
                return True
        return False
    try:
        return rec(tuple([full]*n), 0)
    except TimeoutError:
        return None
