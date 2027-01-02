import itertools, random, sys
sys.setrecursionlimit(10000)
def has_P9(adj_mask, allowed):
    # DFS longest path >=9 in allowed set, bitmask
    # order vertices
    verts=[v for v in range(adj_mask.__len__()) if allowed>>v &1]
    # simple DFS with pruning by remaining
    def dfs(u, seen, depth):
        if depth>=9: return True
        nbrs=adj_mask[u]&allowed&~seen
        while nbrs:
            lsb=nbrs&-nbrs; w=lsb.bit_length()-1; nbrs-=lsb
            if dfs(w,seen|lsb,depth+1): return True
        return False
    return any(dfs(u,1<<u,1) for u in verts)

def iota_le(n,edges,k):
    adj=[0]*n
    for a,b in edges:
        adj[a]|=1<<b; adj[b]|=1<<a
    closed=[adj[i]|(1<<i) for i in range(n)]
    full=(1<<n)-1
    for t in range(k+1):
        for D in itertools.combinations(range(n),t):
            removed=0
            for d in D: removed|=closed[d]
            if not has_P9(adj, full&~removed):
                return True,t,D
    return False,None,None

def cycle_pendants(q,pos):
    edges=[(i,(i+1)%q) for i in range(q)]; n=q
    for p in pos:
        edges.append((p,n)); n+=1
    return n,edges

if __name__=="__main__":
    for m in [20,21,26,27,28]:
        floor=2*m//13
        found=[]
        for q in range(7,m+1):
            l=m-q
            if l>q: continue
            configs=set()
            if l==0: configs.add(())
            else:
                configs.add(tuple(sorted(set((i*q//l)%q for i in range(l)))))
                configs.add(tuple(range(l)))
                random.seed(m*100+q)
                for _ in range(300):
                    configs.add(tuple(sorted(random.sample(range(q),l))))
            for pos in configs:
                if len(pos)!=l: continue
                n,e=cycle_pendants(q,pos)
                ok,t,D=iota_le(n,e,floor-1)
                if not ok:
                    found.append((q,pos))
                    print(m,"extremal cycle+leaves",q,pos,flush=True)
        print(m,"floor",floor,"found",len(found),flush=True)
