"""Core utilities: exact 4-colourability (DSATUR), triangle check, seeds."""
import itertools

BASE_EDGES = [(1,2),(2,3),(0,4),(1,4),(3,5),(4,5),(0,7),(3,7),(4,8),
 (6,8),(7,8),(1,9),(3,9),(6,9),(0,10),(2,10),(5,10),(8,10),
 (9,10),(0,11),(2,11),(6,11),(1,12),(5,12),(7,12),(11,12),(1,13),
 (5,13),(6,13),(7,13),(0,14),(3,14),(6,14),(12,14),(0,15),(1,15),
 (3,15),(8,15),(0,16),(2,16),(5,16),(6,16),(3,17),(4,17),(6,17),
 (10,17),(12,17),(2,18),(5,18),(6,18),(7,18),(15,18),(0,19),(2,19),
 (8,19),(9,19),(12,19),(13,19),(4,20),(9,20),(11,20),(13,20),(14,20),
 (15,20),(16,20),(1,21),(8,21),(11,21),(14,21),(16,21),(17,21),(18,21)]

def adj_masks(n, edges):
    adj=[0]*n
    for u,v in edges:
        adj[u]|=1<<v; adj[v]|=1<<u
    return adj

def edge_count(adj):
    return sum(bin(a).count('1') for a in adj)//2

def triangle_free(adj):
    n=len(adj)
    for u in range(n):
        # neighbours of u with index>u must be independent
        nb=adj[u] & (~((1<<(u+1))-1))
        m=nb
        while m:
            lsb=m & -m; v=lsb.bit_length()-1; m^=lsb
            if adj[v] & nb:
                return False
    return True

def colorable(adj, k=4):
    """Exact DSATUR k-colourability. Returns colouring list or None."""
    n=len(adj)
    color=[-1]*n
    # order heuristic dynamic: saturation, then degree
    deg=[bin(a).count('1') for a in adj]
    def rec(colored):
        if colored==n:
            return True
        # pick uncoloured vertex with max saturation, tie max degree
        best=-1; bestkey=None; bestforbid=0
        for v in range(n):
            if color[v]>=0: continue
            forbid=0
            nb=adj[v]
            while nb:
                lsb=nb & -nb; u=lsb.bit_length()-1; nb^=lsb
                if color[u]>=0: forbid|=1<<color[u]
            key=(bin(forbid).count('1'), deg[v])
            if bestkey is None or key>bestkey:
                bestkey=key; best=v; bestforbid=forbid
        v=best
        for c in range(k):
            if not (bestforbid>>c)&1:
                color[v]=c
                if rec(colored+1): return True
                color[v]=-1
        return False
    if rec(0):
        return color[:]
    return None

def mycielski(n, edges, subset=None):
    """Mycielski construction; subset = vertices to shadow (default all)."""
    adj=adj_masks(n,edges)
    if subset is None: subset=list(range(n))
    shadow={v:n+i for i,v in enumerate(subset)}
    root=n+len(subset)
    new=list(edges)
    for v in subset:
        nb=adj[v]
        while nb:
            lsb=nb & -nb; u=lsb.bit_length()-1; nb^=lsb
            new.append((shadow[v],u))
        new.append((shadow[v],root))
    return root+1, sorted(set(tuple(sorted(e)) for e in new))

def mycielski_graph(k):
    n,edges=2,[(0,1)]
    for _ in range(k-2):
        n,edges=mycielski(n,edges)
    return n,edges

def formula(n):
    return (n-6)**2//4+5

def blowup_edge(n_seed, edges, u, v, U, V):
    """Replace u by independent set size U, v by size V (U,V>=1).
    Returns (n, edges) of blown-up graph."""
    # mapping: seed vertex -> list of new ids
    groups={}
    nxt=0
    for x in range(n_seed):
        sz = U if x==u else V if x==v else 1
        groups[x]=list(range(nxt,nxt+sz)); nxt+=sz
    new=[]
    for a,b in edges:
        for x in groups[a]:
            for y in groups[b]:
                new.append((min(x,y),max(x,y)))
    return nxt, sorted(set(new))

def blowup_vertex(n_seed, edges, u, U):
    return blowup_edge(n_seed, edges, u, u, U, 1) if False else _blowup_general(n_seed,edges,{u:U})

def _blowup_general(n_seed, edges, sizes):
    groups={}; nxt=0
    for x in range(n_seed):
        sz=sizes.get(x,1)
        groups[x]=list(range(nxt,nxt+sz)); nxt+=sz
    new=[]
    for a,b in edges:
        for x in groups[a]:
            for y in groups[b]:
                new.append((min(x,y),max(x,y)))
    return nxt, sorted(set(new))

def edge_params(n_seed, edges, u, v):
    """For edge uv: a=#nbrs of u excl v, b=#nbrs of v excl u,
    c=#vertices adjacent to neither, e_rest=edges among V\\{u,v}."""
    adj=adj_masks(n_seed,edges)
    Nu=set(i for i in range(n_seed) if (adj[u]>>i)&1)-{v}
    Nv=set(i for i in range(n_seed) if (adj[v]>>i)&1)-{u}
    rest=[i for i in range(n_seed) if i not in (u,v)]
    c=len([i for i in rest if i not in Nu and i not in Nv])
    e_rest=sum(1 for a,b in edges if a not in (u,v) and b not in (u,v))
    return len(Nu),len(Nv),c,e_rest

def best_edge_blowup(n_seed, edges, n_target):
    """Best over edges and U,V>=1, U+V=n_target-n_seed+2. Returns list sorted."""
    S=n_target-n_seed+2
    if S<2: return []
    out=[]
    for u,v in edges:
        a,b,c,e_rest=edge_params(n_seed,edges,u,v)
        for U in range(1,S):
            V=S-U
            e=U*V + a*U + b*V + e_rest
            out.append((e,u,v,U,V,a,b,c,e_rest))
    out.sort(reverse=True)
    return out
