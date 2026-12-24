"""Other seed families tried (all worse than base22 / M5 edge blow-ups):
partial Mycielski on Groetzsch (all subsets), Mycielski on Groetzsch
blow-ups, partial Mycielski on base22, one Hajos join, random maximal
supergraphs of a core, and general weight blow-ups of base22/M5."""
import itertools, random
from core import (BASE_EDGES, adj_masks, triangle_free, formula,
                  mycielski, mycielski_graph, best_edge_blowup, _blowup_general)
from coloring import colorable_fast
from ils import random_core_supergraph
from search import edge_list

def evaluate(name,n,e):
    adj=adj_masks(n,e); chi5=not colorable_fast(adj,4)
    diffs=[best_edge_blowup(n,e,nt)[0][0]-formula(nt)
           for nt in range(max(25,n),47)] if chi5 and n<=46 else []
    print(name,"n",n,"edges",len(e),"tri",triangle_free(adj),
          "chi>=5",chi5,"blowup diffs vs formula",diffs)

def hajos(g1,g2,e1,e2):
    n1,ed1=g1; n2,ed2=g2; mp={}; nxt=n1
    for x in range(n2):
        if x==e2[0]: mp[x]=e1[0]
        else: mp[x]=nxt; nxt+=1
    new=[e for e in ed1 if set(e)!=set(e1)]
    new+=[tuple(sorted((mp[a],mp[b]))) for a,b in ed2 if set((a,b))!=set(e2)]
    new.append(tuple(sorted((e1[1],mp[e2[1]]))))
    return nxt,sorted(set(new))

def weight_best(n,e,nt,seed=0,restarts=40):
    """General blow-up weights w_i>=1, sum nt, maximise sum w_a w_b.
    Local transfer hill-climbing, random restarts."""
    rng=random.Random(seed); best=None
    def val(w): return sum(w[a]*w[b] for a,b in e)
    for restart in range(restarts):
        w=[1]*n
        if restart==0:
            b=best_edge_blowup(n,e,nt)[0]; w[b[1]]=b[3]; w[b[2]]=b[4]
        else:
            for _ in range(nt-n): w[rng.randrange(n)]+=1
        cur=val(w)
        while True:
            move=None
            for i in range(n):
                if w[i]<=1: continue
                for j in range(n):
                    if i==j: continue
                    w[i]-=1; w[j]+=1; nv=val(w); w[i]+=1; w[j]-=1
                    if nv>cur and (move is None or nv>move[0]): move=(nv,i,j)
            if not move: break
            cur,i,j=move; w[i]-=1; w[j]+=1
        if best is None or cur>best: best=cur
    return best

if __name__=="__main__":
    m4=mycielski_graph(4)
    found=[]
    for r in (9,10,11):
        for subset in itertools.combinations(range(m4[0]),r):
            n,e=mycielski(m4[0],m4[1],list(subset))
            if not colorable_fast(adj_masks(n,e),4):
                found.append((n,len(e),subset))
    print("partial Mycielski(Groetzsch) chi>=5 seeds:",found)
    for w in [{0:2},{10:2},{5:2}]:
        n,e=_blowup_general(m4[0],m4[1],w); n2,e2=mycielski(n,e)
        evaluate(f"Mycielski(Groetzsch blowup {w})",n2,e2)
    for s in (3,5):
        n,e=mycielski(22,BASE_EDGES,list(range(s)))
        evaluate(f"partial Mycielski base22 s={s}",n,e)
    n,e=hajos(m4,(22,BASE_EDGES),m4[1][0],BASE_EDGES[0])
    evaluate("Hajos Groetzsch+base22 (one choice)",n,e)
    rng=random.Random(7)
    for nt in (25,30,35,40):
        for sname,seed in [("base22",(22,BASE_EDGES)),("M5",mycielski_graph(5))]:
            vals=[len(edge_list(random_core_supergraph(nt,seed,rng)))
                  for _ in range(60)]
            print(f"random core supergraph n={nt} {sname}: "
                  f"max {max(vals)} formula {formula(nt)}")
    for name,(n,e) in [("base22",(22,BASE_EDGES)),("M5",mycielski_graph(5))]:
        diffs=[]
        for nt in range(25,47):
            wb=weight_best(n,e,nt,seed=nt)
            eb=best_edge_blowup(n,e,nt)[0][0]
            diffs.append(wb-eb)
        print(f"general weight blow-up {name}: best-minus-edge-blowup "
              f"per n=25..46: {diffs}")
