import itertools

def has_p9(adj, verts):
    verts=set(verts)
    # DFS paths of 9 vertices
    def dfs(path, seen):
        if len(path)==9: return True
        for nb in adj[path[-1]]:
            if nb in verts and nb not in seen:
                seen.add(nb); path.append(nb)
                if dfs(path,seen): return True
                path.pop(); seen.remove(nb)
        return False
    return any(dfs([v],{v}) for v in verts)

def isolating_sets(adj,n,k):
    res=[]
    for D in itertools.combinations(range(n),k):
        covered=set(D)
        for d in D: covered.update(adj[d])
        if not has_p9(adj,[v for v in range(n) if v not in covered]):
            res.append((set(D),covered))
    return res

def analyze(name,adj,n):
    iso=isolating_sets(adj,n,2)
    print(name,'n',n,'iso2',len(iso))
    for r in [1,2,3,4]:
        bad=[]
        for P in itertools.combinations(range(n),r):
            if not any(set(P)<=cov for D,cov in iso):
                bad.append(P)
        print(' points',r,'bad',len(bad),'/',len(list(itertools.combinations(range(n),r))),'examples',bad[:10])
    # size1 iso?
    print(' iso1',len(isolating_sets(adj,n,1)))
    # L1: x nonleaf, exists d s.t. (H-x)-N[d] no P9 ; equivalently iso of H-x size1
    # L3: x nonleaf, y arbitrary, exists d s.t. (H-x)-N[d] plus pendant at y (if y not deleted) no P9
    # model pendant vertex n attached y, check residual in augmented graph after deleting x and N[d] (d in H, d!=x maybe)
    def aug_adj():
        a=[set(s) for s in adj]+[set()]
        return a
    badL1=[]; badL3=[]; badL2pend=[]
    leaves=[v for v in range(n) if len(adj[v])==1]
    for x in range(n):
        # L1
        ok=False
        for d in range(n):
            if d==x: continue
            covered={x,d}|adj[d]
            if not has_p9(adj,[v for v in range(n) if v not in covered]): ok=True;break
        if not ok: badL1.append(x)
        for y in range(n):
            if y==x: continue
            # L3 pendant at y after deleting x, choose d
            ok=False
            for d in range(n):
                if d==x: continue
                covered={x,d}|adj[d]
                verts=[v for v in range(n) if v not in covered]
                # augmented adjacency with pendant n attached to y if y in verts
                a=[set(s) for s in adj]+[set()]
                if y in verts:
                    a[y].add(n); a[n].add(y); verts2=verts+[n]
                else:
                    verts2=verts
                if not has_p9(a,verts2): ok=True;break
            if not ok: badL3.append((x,y))
            # L2+pendant: delete N[x], choose d, pendant at y
            ok=False
            for d in range(n):
                covered={x,d}|adj[x]|adj[d]
                verts=[v for v in range(n) if v not in covered]
                a=[set(s) for s in adj]+[set()]
                if y in verts:
                    a[y].add(n); a[n].add(y); verts2=verts+[n]
                else: verts2=verts
                if not has_p9(a,verts2): ok=True;break
            if not ok: badL2pend.append((x,y))
    print(' leaves',leaves,'badL1',badL1,'badL3',badL3[:20],len(badL3),'badL2pend',badL2pend[:20],len(badL2pend))

# C13
adj=[{(i-1)%13,(i+1)%13} for i in range(13)]
analyze('C13',adj,13)
# C12+ leaf 12 attached 0
adj=[{(i-1)%12,(i+1)%12} for i in range(12)]+[set()]
adj[0].add(12); adj[12].add(0)
analyze('C12+',adj,13)
# C12
adj=[{(i-1)%12,(i+1)%12} for i in range(12)]
analyze('C12',adj,12)
