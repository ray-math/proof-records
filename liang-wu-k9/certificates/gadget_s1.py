import itertools, sys
from multiprocessing import Pool
sys.path.insert(0,'/tmp')
from fast_iota import iota_le

def H_edges(kind):
    if kind=='C13':
        return 13,[(i,(i+1)%13) for i in range(13)]
    else:
        return 13,[(i,(i+1)%12) for i in range(12)]+[(0,12)]

def check_B(args):
    kind,x,y,z=args
    n,e=H_edges(kind)
    # v13 a14 b15 c16
    e=e+[(13,14),(13,15),(13,16),(14,x),(15,y),(16,z)]
    ok,t,D=iota_le(17,e,2)
    return (kind,x,y,z,ok,t)

def check_C(args):
    # C gadget outside: v13,l14,a15,d16,y17(leaf of d); boundary a-x, d-z, z in H with deg_H(z)=1? 
    # Wait earlier: z is in H, deg_H(z)=1. For C13 no deg1 vertex -> C-type s1 impossible with H=C13?
    # For C12+, z=leaf12 only. But also consider general z any (if our degree argument missed) enumerate all.
    kind,x,z=args
    n,e=H_edges(kind)
    e=e+[(13,14),(13,15),(13,16),(16,17),(15,x),(16,z)]
    ok,t,D=iota_le(18,e,2)
    return (kind,x,z,ok,t)

def check_T(args):
    # triangle types: v13,a14,b15,c16; edges v-a,v-b,a-b,v-c plus type-specific extra gadget vertices/edges and boundary stubs
    # T1 (3,3,1): a,b deg3, c leaf; stubs a-x,b-y
    # T2 (3,2,2): a deg3,b deg2,c deg2; stubs a-x,c-y (b no stub)
    # T3 (2,2,3): a,b deg2,c deg3; stubs c-x,c-y? c neighbors v + two stubs x,y
    # T4 e_int2: v-a,v-b,v-c,a-b,b-c; a deg3 stub x, b deg3 no stub, c deg2; plus? boundary total1? Wait e_out1, only a stub.
    #   Then residual component H plus isolated? m: H13 + gadget edges: v-a,v-b,v-c,a-b,b-c,a-x =6 total19. ok
    typ,kind,x,y=args
    n,e=H_edges(kind)
    base=[(13,14),(13,15),(13,16),(14,15)]
    if typ=='T1': e=e+base+[(14,x),(15,y)]
    elif typ=='T2': e=e+base+[(14,x),(16,y)]
    elif typ=='T3': e=e+base+[(16,x),(16,y)]
    elif typ=='T4': e=e+[(13,14),(13,15),(13,16),(14,15),(15,16),(14,x)]
    ok,t,D=iota_le(17,e,2)
    return (typ,kind,x,y,ok,t)

if __name__=='__main__':
    with Pool(4) as pool:
        tasks=[]
        for kind in ['C13','C12+']:
            for x in range(13):
                for y in range(13):
                    for z in range(13):
                        tasks.append((kind,x,y,z))
        bad=[r for r in pool.imap_unordered(check_B,tasks,chunksize=20) if not r[4]]
        print('B s1 total',len(tasks),'bad',len(bad),bad[:10],flush=True)
        tasks=[(kind,x,z) for kind in ['C13','C12+'] for x in range(13) for z in range(13)]
        bad=[r for r in pool.imap_unordered(check_C,tasks,chunksize=20) if not r[3]]
        print('C s1 total',len(tasks),'bad',len(bad),bad[:10],flush=True)
        tasks=[(typ,kind,x,y) for typ in ['T1','T2','T3','T4'] for kind in ['C13','C12+'] for x in range(13) for y in range(13)]
        bad=[r for r in pool.imap_unordered(check_T,tasks,chunksize=20) if not r[4]]
        print('T s1 total',len(tasks),'bad',len(bad),bad[:10],flush=True)
