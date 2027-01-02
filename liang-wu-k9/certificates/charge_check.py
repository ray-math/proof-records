import itertools, sys, math
def residual_ok(core_type,q,leaves,D):
    D=set(D)
    covered=[False]*q
    for d in D:
        covered[d]=True
        if core_type=='cycle':
            covered[(d-1)%q]=True; covered[(d+1)%q]=True
        else:
            if d>0: covered[d-1]=True
            if d<q-1: covered[d+1]=True
    segs=[]
    if core_type=='cycle':
        if all(covered): return True
        if not any(covered):
            return q+(1 if leaves else 0)<=8
        start=next(i for i in range(q) if covered[i])
        cur=[]
        for k in range(1,q+1):
            i=(start+k)%q
            if covered[i]:
                if cur: segs.append(cur); cur=[]
            else:
                cur.append(i)
        if cur: segs.append(cur)
    else:
        cur=[]
        for i in range(q):
            if covered[i]:
                if cur: segs.append(cur); cur=[]
            else: cur.append(i)
        if cur: segs.append(cur)
    leafset=set(leaves)
    for seg in segs:
        length=len(seg)+(1 if seg[0] in leafset else 0)+(1 if seg[-1] in leafset else 0)
        if length>8: return False
    return True


# Charge lemma finite check, m<=20.
# B_ub = min(d_out_min, floor(d_max/t), I_max + floor((d_max-I_max)/2))
# Token model: tokens charged to core vertices, a_i<=1 internal / <=2 path ends,
# adjacent charged vertices forbidden except near path ends. This dominates
# actual stub configurations (r<=6). X-adjacent charged vertices forbidden
# except near path ends / same vertex.

def token_dp(core_type,q,weights,forbidden):
    # weights[i][type], type 0=none,1=core token,2=leaf token,3=end double token.
    # Adjacent charged vertices: forbidden except leaf-at-1/q-2 with core neighbor,
    # and end-double with leaf-at-1/q-2 (overestimate).
    def adj_allowed(i,prev,cur):
        # pair (i-1,i), types prev,cur nonzero
        if core_type=='cycle': return False
        if prev==2 and cur==1 and (i-1==1 or i-1==q-2): return True
        if prev==1 and cur==2 and (i==1 or i==q-2): return True
        # type3 = leaf double at path end, type4 = core double at path end
        if prev==3 and cur in (1,2) and i==1: return True
        if prev in (1,2) and cur==3 and i==q-1: return True
        return False
    types_at=lambda i: [0,1,2,3,4] if (core_type=='path' and i in (0,q-1)) else [0,1,2]
    if core_type=='path':
        dp={0:0}
        for i in range(q):
            ndp={}
            for prev,pv in dp.items():
                for cur in types_at(i):
                    if cur>0 and forbidden[i]: continue
                    if weights[i][cur] is None: continue
                    if prev>0 and cur>0 and not adj_allowed(i,prev,cur): continue
                    ndp[cur]=max(ndp.get(cur,-10**9),pv+weights[i][cur])
            dp=ndp
        return max(dp.values())
    else:
        best=0
        for first in types_at(0):
            if first>0 and forbidden[0]: continue
            if weights[0][first] is None: continue
            dp={first:weights[0][first]}
            for i in range(1,q):
                ndp={}
                for prev,pv in dp.items():
                    for cur in types_at(i):
                        if cur>0 and forbidden[i]: continue
                        if weights[i][cur] is None: continue
                        if prev>0 and cur>0 and not adj_allowed(i,prev,cur): continue
                        if i==q-1 and cur>0 and first>0: continue
                        ndp[cur]=max(ndp.get(cur,-10**9),pv+weights[i][cur])
                dp=ndp
            best=max(best,max(dp.values()))
        return best

def check_piece(core_type,q,leaves):
    leafset=set(leaves); L=len(leaves)
    m=(q if core_type=='cycle' else q-1)+L
    degcore=[(2 if core_type=='cycle' else (1 if i in (0,q-1) else 2))+(1 if i in leafset else 0) for i in range(q)]
    iota=None; optD=[]
    for k in range(0,8):
        optD=[D for D in itertools.combinations(range(q),k) if residual_ok(core_type,q,leaves,D)]
        if optD:
            iota=k; break
    if iota is None: return [],False
    sp=2*m-13*iota+(2 if core_type=='cycle' and q==12 and L==0 else 0)
    if sp<0: return [],False
    if core_type=='cycle':
        dbound=q//2
    else:
        dbound=q//2+4
    if sp>=dbound:
        return [],False
    points=[]
    for i in range(q):
        if degcore[i]<=2: points.append(('c',i))
    for i in leaves: points.append(('l',i))
    pidx={p:i for i,p in enumerate(points)}
    cap={}
    for p in points:
        if p[0]=='l':
            cap[p]=1 if degcore[p[1]]==3 else 2
        else:
            i=p[1]
            if degcore[i]==1: cap[p]=2
            elif degcore[i]==2:
                neigh=[]
                if core_type=='cycle': neigh=[degcore[(i-1)%q],degcore[(i+1)%q]]
                else:
                    if i>0: neigh.append(degcore[i-1])
                    if i<q-1: neigh.append(degcore[i+1])
                if i in leafset: neigh.append(1)
                cap[p]=1 if sum(neigh)<=4 else 0
            else: cap[p]=0
    covers=[]
    for D in optD:
        Dset=set(D); mask=0
        for p in points:
            if p[0]=='c':
                i=p[1]
                covered=i in Dset or i-1 in Dset or i+1 in Dset or (core_type=='cycle' and ((i-1)%q in Dset or (i+1)%q in Dset))
            else:
                covered=p[1] in Dset
            if covered: mask|=1<<pidx[p]
        covers.append((D,mask))
    cover_masks=[mask for _,mask in covers]
    cache={}
    def coverable(mask):
        if mask not in cache:
            cache[mask]=any(mask & ~cm==0 for cm in cover_masks)
        return cache[mask]
    def adjacent_points(p,r):
        if p==r: return False
        if p[0]=='c' and r[0]=='c':
            return abs(p[1]-r[1])==1 or (core_type=='cycle' and {p[1],r[1]}=={0,q-1})
        if p[0]=='l' and r[0]=='c': return p[1]==r[1]
        if p[0]=='c' and r[0]=='l': return p[1]==r[1]
        return False
    failures=[]
    rmax=0
    while sp+3*(rmax+1)<dbound:
        rmax+=1
    rmax=min(rmax,5)
    for r in range(0,rmax+1):
        for X in itertools.combinations(points,r):
            xmask=0
            for p in X: xmask|=1<<pidx[p]
            if not coverable(xmask): continue
            Xset=set(X)
            pool=[p for p in points if p not in Xset]
            incompat=[p for p in pool if not coverable(xmask|(1<<pidx[p]))]
            if incompat: t=1
            else:
                t=99
                for Y in itertools.combinations(pool,2):
                    # support of an item: points independent except near path ends; allow all pairs (overestimate t small)
                    if not coverable(xmask|(1<<pidx[Y[0]])|(1<<pidx[Y[1]])):
                        t=2; break
                if t==99:
                    for Y in itertools.combinations(pool,3):
                        mm=xmask
                        for p in Y: mm|=1<<pidx[p]
                        if not coverable(mm):
                            t=3; break
            if t==99: continue
            xcharged=set(p[1] for p in X)
            forbidden=[False]*q
            for i in range(q):
                if i in xcharged: continue
                for j in xcharged:
                    if abs(i-j)==1 or (core_type=='cycle' and {i,j}=={0,q-1}):
                        pair=(min(i,j),max(i,j))
                        near_end = core_type=='path' and (pair[0]<=1 or pair[0]>=q-3)
                        if not near_end:
                            forbidden[i]=True
            incompat_set=set(incompat)
            def make_weights(kind,D=None):
                weights=[]
                for i in range(q):
                    # type indicators
                    core_avail = ('c',i) in cap and cap[('c',i)]>0
                    leaf_avail = i in leafset
                    if kind=='d':
                        core_w=1 if core_avail else 0
                        leaf_w=1 if leaf_avail else 0
                    elif kind=='i':
                        core_w=1 if core_avail and ('c',i) in incompat_set else 0
                        leaf_w=1 if leaf_avail and ('l',i) in incompat_set else 0
                    elif kind=='out':
                        Dset=set(D)
                        core_out = not (i in Dset or i-1 in Dset or i+1 in Dset or (core_type=='cycle' and ((i-1)%q in Dset or (i+1)%q in Dset)))
                        leaf_out = i not in Dset
                        core_w=1 if core_avail and core_out else 0
                        leaf_w=1 if leaf_avail and leaf_out else 0
                    # type3 leaf double: leaf mu2 or leaf+core; type4 core double: endpoint deg1 mu2
                    opts3=[]
                    if leaf_avail: opts3.append(2*leaf_w if kind!='d' else 2)
                    if leaf_avail and core_avail: opts3.append(leaf_w+core_w if kind!='d' else 2)
                    w4=(2*core_w if kind!='d' else 2) if (core_avail and degcore[i]==1) else None
                    weights.append([0,
                                    core_w if core_avail else None,
                                    leaf_w if leaf_avail else None,
                                    max(opts3) if opts3 else None,
                                    w4])
                return weights
            dmax=token_dp(core_type,q,make_weights('d'),forbidden)
            imax=token_dp(core_type,q,make_weights('i'),forbidden)
            dout=10**9
            for D,cm in covers:
                if xmask & ~cm: continue
                val=token_dp(core_type,q,make_weights('out',D),forbidden)
                dout=min(dout,val)
            ub=min(dout,dmax//t,imax+(dmax-imax)//2)
            budget=3*r+sp
            if ub>budget:
                failures.append((ub-budget,core_type,q,tuple(leaves),m,iota,sp,X,t,dmax,imax,dout,ub,budget))
    return failures,True

def main(mmax):
    allfail=[]; count=0; checked=0
    for core_type in ['cycle','path']:
        for q in range(3,80):
            maxL=mmax-(q if core_type=='cycle' else q-1)
            if maxL<0: continue
            for L in range(maxL+1):
                for leaves in itertools.combinations(range(q),L):
                    leafset=set(leaves); bad=False
                    for i in leaves:
                        for j in [i+1]+([0] if core_type=='cycle' and i==q-1 else []):
                            if j in leafset:
                                di=(2 if core_type=='cycle' or 0<i<q-1 else 1)+1
                                dj=(2 if core_type=='cycle' or 0<j<q-1 else 1)+1
                                if di==3 and dj==3: bad=True
                    if bad: continue
                    count+=1
                    f,was=check_piece(core_type,q,list(leaves))
                    if was: checked+=1
                    allfail.extend(f)
    print('pieces',count,'nontrivial',checked,'ub failures',len(allfail))
    allfail.sort(reverse=True)
    for f in allfail[:60]: print(f)

if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 20)
