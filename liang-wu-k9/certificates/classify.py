import itertools, sys
sys.path.insert(0, '../019-k9-cap')
from charge_check import residual_ok

# Enumerate caterpillar base pieces (core path/cycle + nonadjacent leaves),
# compute s', and B_max = max number of pairwise token-disjoint blocked
# supports (support = 1..3 attachment points, pairwise nonadjacent across
# all supports, not covered by any optimal isolating set).
# Attachment points: core vertices of degree<=2 and leaves.
# This is a superset model of actual stub configurations (endpoint double
# tokens ignored), so B_max is an upper bound for gadgets charged to piece.

def piece_data(core_type,q,leaves,Ktarget=None):
    leafset=set(leaves); L=len(leaves)
    m=(q if core_type=='cycle' else q-1)+L
    deg=[(2 if core_type=='cycle' else (1 if i in (0,q-1) else 2))+(1 if i in leafset else 0) for i in range(q)]
    iota=None; optD=[]
    for k in range(0,9):
        optD=[D for D in itertools.combinations(range(q),k) if residual_ok(core_type,q,leaves,D)]
        if optD:
            iota=k; break
    sp=2*m-13*iota+(2 if core_type=='cycle' and q==12 and L==0 else 0)
    points=[]
    for i in range(q):
        if deg[i]<=2: points.append(('c',i))
    for i in leaves: points.append(('l',i))
    # adjacency between points (in piece graph)
    def adj(p,r):
        if p==r: return False
        if p[0]=='c' and r[0]=='c':
            return abs(p[1]-r[1])==1 or (core_type=='cycle' and {p[1],r[1]}=={0,q-1})
        if p[0]=='l' and r[0]=='c': return p[1]==r[1]
        if p[0]=='c' and r[0]=='l': return p[1]==r[1]
        return False
    # cover masks of optimal D (core centers suffice)
    covers=[]
    for D in optD:
        Dset=set(D); mask=0
        for idx,p in enumerate(points):
            if p[0]=='c':
                i=p[1]
                cov = i in Dset or (i-1) in Dset or (i+1) in Dset or \
                      (core_type=='cycle' and ((i-1)%q in Dset or (i+1)%q in Dset))
            else:
                cov = p[1] in Dset
            if cov: mask|=1<<idx
        covers.append(mask)
    def coverable(mask):
        return any(mask & ~cm==0 for cm in covers)
    # blocked supports: independent subsets size1..3, uncovered
    supports=[]
    n=len(points)
    for r in (1,2,3):
        for idxs in itertools.combinations(range(n),r):
            if any(adj(points[a],points[b]) for a,b in itertools.combinations(idxs,2)): continue
            mask=0
            for a in idxs: mask|=1<<a
            if not coverable(mask):
                # conflict mask: points adjacent to support points (cannot be used by others)
                conf=mask
                for a in idxs:
                    for b in range(n):
                        if adj(points[a],points[b]): conf|=1<<b
                supports.append((mask,conf,idxs))
    # token capacity: max independent set of attachment points
    adjmask=[0]*n
    for a in range(n):
        for b in range(n):
            if adj(points[a],points[b]): adjmask[a]|=1<<b
    from functools import lru_cache
    @lru_cache(maxsize=None)
    def mis(mask):
        if mask==0: return 0
        a=(mask & -mask).bit_length()-1
        return max(mis(mask & ~(1<<a)), 1+mis(mask & ~(1<<a) & ~adjmask[a]))
    dcap=mis((1<<n)-1) if n<=26 else n
    # prefilter: Bmax <= dcap/umin
    if supports:
        umin=min(len(s[2]) for s in supports)
        if dcap//umin < sp-1:
            sing=[points[s[2][0]] for s in supports if len(s[2])==1]
            return dict(core=core_type,q=q,leaves=tuple(leaves),m=m,iota=iota,sp=sp,
                        npoints=n,dcap=dcap,Bmax=dcap//umin,pack=None,points=points,sing=sing,
                        nsupport=len(supports))
    # max packing of supports with disjoint conflict masks
    best=[0]; bestpack=[None]
    # search packing of size Ktarget (default sp-1); Bmax reported as
    # Ktarget if found, else <Ktarget (exact value not needed)
    K=Ktarget if Ktarget is not None else sp-1
    umin=min(len(s[2]) for s in supports) if supports else 1
    # order supports small first
    supports.sort(key=lambda s: len(s[2]))
    found=[None]
    def rec(i,used,pack):
        if found[0] is not None: return
        if len(pack)>=K:
            found[0]=list(pack); return
        if i>=len(supports): return
        free=n-bin(used).count('1')
        if len(pack)+free//umin<K: return
        mask,conf,idxs=supports[i]
        if mask & used==0:
            pack.append(idxs); rec(i+1,used|conf,pack); pack.pop()
            if found[0] is not None: return
        rec(i+1,used,pack)
    if supports:
        rec(0,0,[])
    if found[0] is not None:
        best[0]=K; bestpack[0]=found[0]
    else:
        best[0]=K-1; bestpack[0]=None
    # singleton bad points, pairfail, triplefail existence
    sing=[points[s[2][0]] for s in supports if len(s[2])==1]
    return dict(core=core_type,q=q,leaves=tuple(leaves),m=m,iota=iota,sp=sp,
                npoints=n,dcap=dcap,Bmax=best[0],pack=bestpack[0],points=points,sing=sing,
                nsupport=len(supports))

def main(mmax=22):
    rows=[]
    for core_type in ['cycle','path']:
        for q in range(3,40):
            maxL=mmax-(q if core_type=='cycle' else q-1)
            if maxL<0: continue
            for L in range(maxL+1):
                for leaves in itertools.combinations(range(q),L):
                    leafset=set(leaves); bad=False
                    for i in leaves:
                        js=[i+1]+([0] if core_type=='cycle' and i==q-1 else [])
                        for j in js:
                            if j in leafset:
                                di=(2 if core_type=='cycle' or 0<i<q-1 else 1)+1
                                dj=(2 if core_type=='cycle' or 0<j<q-1 else 1)+1
                                if di==3 and dj==3: bad=True
                    if bad: continue
                    d=piece_data(core_type,q,list(leaves))
                    if d['sp']>=2 and d['Bmax']>=d['sp']-1:
                        rows.append(d)
    print(f"pieces with Bmax >= s'-1 (m<={mmax}): {len(rows)}")
    for d in sorted(rows,key=lambda d:(d['sp'],d['m'],d['core'],d['q'],d['leaves'])):
        packpts=[[d['points'][i] for i in sup] for sup in (d['pack'] or [])]
        print(d['core'], 'q=',d['q'],'leaves=',d['leaves'],'m=',d['m'],'iota=',d['iota'],
              "s'=",d['sp'],'Bmax=',d['Bmax'],'singbad=',d['sing'],'pack=',packpts)

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 22)
