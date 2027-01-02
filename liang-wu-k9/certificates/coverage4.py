import itertools
exec(open('/home/hatch/workspace/proactivity/019-k9-tight/coverage.py').read().split("# C13")[0])

def test_delete2_pendant(name,adj,n):
    bad=[]
    for Y in itertools.combinations(range(n),2):
        for x in range(n):
            if x in Y: continue
            ok=False
            for d in range(n):
                if d in Y: continue
                covered=set(Y)|{d}|adj[d]
                verts=[v for v in range(n) if v not in covered]
                a=[set(s) for s in adj]+[set()]; verts2=list(verts)
                if x in verts:
                    a[x].add(n); a[n].add(x); verts2.append(n)
                if not has_p9(a,verts2): ok=True;break
            if not ok: bad.append((Y,x))
    print(name,'delete2+pendant bad',len(bad),bad[:5])

for name,adj,n in [
 ('C13',[{(i-1)%13,(i+1)%13} for i in range(13)],13),
 ('C12',[{(i-1)%12,(i+1)%12} for i in range(12)],12),
]:
    test_delete2_pendant(name,adj,n)
adj=[{(i-1)%12,(i+1)%12} for i in range(12)]+[set()]; adj[0].add(12); adj[12].add(0)
test_delete2_pendant('C12+',adj,13)
