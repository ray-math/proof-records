import itertools, sys
sys.path.insert(0,'../019-k9-cap')
from charge_check import residual_ok
from classify import piece_data
from classify_small import build, iota_graph, point_vertex

def canonical(core,q,leaves):
    S=set(leaves)
    def tup(s): return tuple(sorted(s))
    cands=[tup(S)]
    if core=='path':
        cands.append(tup({q-1-i for i in S}))
    else:
        for r in range(q):
            cands.append(tup({(i+r)%q for i in S}))
            cands.append(tup({(r-i)%q for i in S}))
    return tup(S)==min(cands)

def shapes(mt,it):
    out=[]
    for core in ['cycle','path']:
        for q in range(3,mt+2):
            L=mt-(q if core=='cycle' else q-1)
            if L<0 or L>q: continue
            for leaves in itertools.combinations(range(q),L):
                if not canonical(core,q,leaves): continue
                leafset=set(leaves); bad=False
                for i in leaves:
                    for j in [i+1]+([0] if core=='cycle' and i==q-1 else []):
                        if j in leafset:
                            di=(2 if core=='cycle' or 0<i<q-1 else 1)+1
                            dj=(2 if core=='cycle' or 0<j<q-1 else 1)+1
                            if di==3 and dj==3: bad=True
                if bad: continue
                # iota check: no D size it-1, some D size it (core centers)
                if any(residual_ok(core,q,list(leaves),D) for D in itertools.combinations(range(q),it-1)):
                    continue
                if not any(residual_ok(core,q,list(leaves),D) for D in itertools.combinations(range(q),it)):
                    continue
                out.append((core,q,leaves))
    return out

def supports_of(core,q,leaves,it,points):
    optD=[D for D in itertools.combinations(range(q),it) if residual_ok(core,q,list(leaves),D)]
    def covered(sup):
        for D in optD:
            Dset=set(D); ok=True
            for p in sup:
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
    sups=[]
    for r in (1,2,3):
        for sup in itertools.combinations(points,r):
            if any(adjp(a,b) for a,b in itertools.combinations(sup,2)): continue
            if not covered(sup): sups.append(sup)
    return sups

def main():
    for (mt,it,st) in [(15,2,4),(16,2,6),(20,2,14),(13,1,13),(14,2,2)]:
        sh=shapes(mt,it)
        print(f"\n=== m={mt} iota={it} s'={st}: canonical shapes={len(sh)}")
        worst_ns=0; worst_pend=0; sing_shapes=0; pack_found=0
        for core,q,leaves in sh:
            d=piece_data(core,q,list(leaves),Ktarget=st-1)
            if d['Bmax']>=st-1: pack_found+=1
            if d['sing']: sing_shapes+=1
            adj,leafv=build(core,q,leaves)
            # pendant cost max over attachment points
            for p in d['points']:
                z=point_vertex(p,leafv)
                adj2={v:set(ws) for v,ws in adj.items()}; nxt=max(adj2)+1
                adj2[nxt]={z}; adj2[z].add(nxt)
                k,_=iota_graph(adj2,4); worst_pend=max(worst_pend,k)
            # neighbor-save cost for blocked supports size>=2
            if mt in (15,16):
                sups=supports_of(core,q,leaves,it,d['points'])
                for sup in sups:
                    if len(sup)<2: continue
                    best=99
                    for x in sup:
                        xv=point_vertex(x,leafv)
                        adj2={v:set(ws) for v,ws in adj.items() if v!=xv}
                        for v in adj2: adj2[v].discard(xv)
                        nxt=(max(adj2)+1) if adj2 else 0
                        for y in sup:
                            if y==x: continue
                            yv=point_vertex(y,leafv)
                            adj2[nxt]={yv}; adj2[yv].add(nxt); nxt+=1
                        k,_=iota_graph(adj2,3); best=min(best,k)
                    worst_ns=max(worst_ns,best)
        print(' shapes with packing>=s-1:',pack_found,'singleton-bad shapes:',sing_shapes,
              'worst pendant iota:',worst_pend,'worst neighbor-save iota:',worst_ns if mt in (15,16) else '-')

if __name__=='__main__':
    main()
