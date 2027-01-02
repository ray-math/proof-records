import itertools, sys
sys.path.insert(0,'../019-k9-cap')
from charge_check import residual_ok
from classify import piece_data

# Build explicit piece graph: vertices 0..q-1 core, q.. leaves
def build(core,q,leaves):
    adj={}
    def add(a,b):
        adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    for i in range(q): adj.setdefault(i,set())
    rng=range(q) if core=='cycle' else range(q-1)
    for i in rng: add(i,(i+1)%q)
    leafv={}
    for j,i in enumerate(leaves):
        v=q+j; leafv[i]=v; adj.setdefault(v,set()); add(i,v)
    return adj,leafv

def longest_path(adj,verts):
    verts=set(verts); best=0
    def dfs(v,used):
        nonlocal best
        best=max(best,len(used))
        for w in adj[v]:
            if w in verts and w not in used:
                used.add(w); dfs(w,used); used.remove(w)
    for v in verts: dfs(v,{v})
    return best

def iota_graph(adj,Kmax=4):
    verts=list(adj)
    for k in range(Kmax+1):
        for D in itertools.combinations(verts,k):
            removed=set(D)
            for d in D: removed.update(adj[d])
            rest=[v for v in verts if v not in removed]
            if longest_path(adj,rest)<=8:
                return k,D
    return None,None

def point_vertex(p,leafv):
    return p[1] if p[0]=='c' else leafv[p[1]]

def main():
    for (mt,it,st) in [(8,1,3),(14,2,2)]:
        shapes=[]
        for core in ['cycle','path']:
            for q in range(3,mt+2):
                L=mt-(q if core=='cycle' else q-1)
                if L<0 or L>q: continue
                for leaves in itertools.combinations(range(q),L):
                    leafset=set(leaves); bad=False
                    for i in leaves:
                        for j in [i+1]+([0] if core=='cycle' and i==q-1 else []):
                            if j in leafset:
                                di=(2 if core=='cycle' or 0<i<q-1 else 1)+1
                                dj=(2 if core=='cycle' or 0<j<q-1 else 1)+1
                                if di==3 and dj==3: bad=True
                    if bad: continue
                    d=piece_data(core,q,list(leaves),Ktarget=3)
                    if d['iota']!=it or d['sp']!=st: continue
                    shapes.append((core,q,leaves,d))
        print(f"\n=== m={mt} iota={it} s'={st}: shapes={len(shapes)}")
        for core,q,leaves,d in shapes:
            # B>=2? piece_data Ktarget=3: Bmax=3 if packing3 else 2 (not exact below)
            d2=piece_data(core,q,list(leaves),Ktarget=2)
            adj,leafv=build(core,q,leaves)
            # all blocked supports via cover masks: reuse points, recompute covers
            # optimal core D
            optD=[D for D in itertools.combinations(range(q),it) if residual_ok(core,q,list(leaves),D)]
            points=d['points']
            def covered_by_opt(support):
                for D in optD:
                    Dset=set(D); ok=True
                    for p in support:
                        if p[0]=='c':
                            i=p[1]
                            cov=i in Dset or (i-1) in Dset or (i+1) in Dset or (core=='cycle' and ((i-1)%q in Dset or (i+1)%q in Dset))
                        else:
                            cov=p[1] in Dset
                        if not cov: ok=False; break
                    if ok: return True
                return False
            def adjp(p,r):
                if p==r: return False
                if p[0]=='c' and r[0]=='c': return abs(p[1]-r[1])==1 or (core=='cycle' and {p[1],r[1]}=={0,q-1})
                if p[0]=='l' and r[0]=='c': return p[1]==r[1]
                if p[0]=='c' and r[0]=='l': return p[1]==r[1]
                return False
            supports=[]
            for r in (2,3):
                for sup in itertools.combinations(points,r):
                    if any(adjp(a,b) for a,b in itertools.combinations(sup,2)): continue
                    if not covered_by_opt(sup): supports.append(sup)
            # neighbor-save cost for each support: min_x iota(piece - x + pendants at others)
            ns_bad=[]
            for sup in supports:
                best=99
                for x in sup:
                    xv=point_vertex(x,leafv)
                    adj2={v:set(ws) for v,ws in adj.items() if v!=xv}
                    for v in adj2: adj2[v].discard(xv)
                    nxt=max(adj2)+1 if adj2 else 0
                    for y in sup:
                        if y==x: continue
                        yv=point_vertex(y,leafv)
                        adj2[nxt]={yv}; adj2[yv].add(nxt); nxt+=1
                    k,_=iota_graph(adj2,3)
                    best=min(best,k)
                if best>it-1: ns_bad.append((sup,best))
            print(core,'q=',q,'leaves=',leaves,'dcap=',d['dcap'],'B>=2:',d2['Bmax']>=2,
                  'B>=3:',d['Bmax']>=3,'supports=',len(supports),
                  'neighbor-save fails:',len(ns_bad), ns_bad[:6])

if __name__=='__main__':
    main()
