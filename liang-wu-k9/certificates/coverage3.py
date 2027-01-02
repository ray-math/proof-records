import itertools
exec(open('/home/hatch/workspace/proactivity/019-k9-tight/coverage.py').read().split("# C13")[0])

def pendant_test(name,adj,n):
    bad=[]
    for x in range(n):
        if len(adj[x])==1: continue
        others=[v for v in range(n) if v!=x]
        for Y in itertools.combinations(others,2):
            ok=False
            for d in range(n):
                if d==x: continue
                covered={x,d}|adj[d]
                verts=[v for v in range(n) if v not in covered]
                a=[set(s) for s in adj]+[set(),set()]
                verts2=list(verts)
                for i,y in enumerate(Y):
                    if y in verts:
                        a[y].add(n+i); a[n+i].add(y); verts2.append(n+i)
                if not has_p9(a,verts2): ok=True;break
            if not ok: bad.append((x,Y))
    print(name,'pendant2 bad',len(bad),bad[:5])

adj=[{(i-1)%12,(i+1)%12} for i in range(12)]
pendant_test('C12',adj,12)
adj=[{(i-1)%13,(i+1)%13} for i in range(13)]
pendant_test('C13',adj,13)
adj=[{(i-1)%12,(i+1)%12} for i in range(12)]+[set()]; adj[0].add(12); adj[12].add(0)
pendant_test('C12+',adj,13)

# pair coverage for all-A m14 examples: C14, C13+leaf, C12+2 leaves (positions)
def pair_cov(name,adj,n,iota):
    iso=isolating_sets(adj,n,iota)
    bad=[P for P in itertools.combinations(range(n),2) if not any(set(P)<=cov for D,cov in iso)]
    bad1=[P for P in itertools.combinations(range(n),1) if not any(set(P)<=cov for D,cov in iso)]
    print(name,'iso',len(iso),'bad1',len(bad1),'bad2',len(bad),bad[:5])

adj=[{(i-1)%14,(i+1)%14} for i in range(14)]; pair_cov('C14',adj,14,2)
adj=[{(i-1)%13,(i+1)%13} for i in range(13)]+[set()]; adj[0].add(13); adj[13].add(0); pair_cov('C13+leaf',adj,14,2)
for pos in [(0,2),(0,3),(0,4),(0,5),(0,6)]:
    adj=[{(i-1)%12,(i+1)%12} for i in range(12)]+[set(),set()]
    for leaf,p in zip([12,13],pos): adj[p].add(leaf); adj[leaf].add(p)
    pair_cov(f'C12+2leaf{pos}',adj,14,2)
# m8 path9, m9 C9 pair coverage iota1
adj=[set() for _ in range(9)]
for i in range(8): adj[i].add(i+1); adj[i+1].add(i)
pair_cov('P9(m8)',adj,9,1)
adj=[{(i-1)%9,(i+1)%9} for i in range(9)]; pair_cov('C9(m9)',adj,9,1)
