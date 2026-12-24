"""Local search / simulated annealing: maximise edges s.t. triangle-free
and not 4-colourable (exact DSATUR check whenever a core edge is removed;
moves that keep a fixed non-4-colourable core subgraph need no check)."""
import random, time, math
from core import adj_masks, triangle_free, formula, BASE_EDGES, mycielski_graph, best_edge_blowup, blowup_edge
from coloring import colorable_fast

def addable_edges(adj):
    n=len(adj); out=[]
    for u in range(n):
        for v in range(u+1,n):
            if not (adj[u]>>v)&1 and adj[u]&adj[v]==0:
                out.append((u,v))
    return out

def edge_list(adj):
    return [(u,v) for u in range(len(adj)) for v in range(u+1,len(adj)) if (adj[u]>>v)&1]

def apply(adj, remove, add):
    adj=adj[:]
    for u,v in remove:
        adj[u]&=~(1<<v); adj[v]&=~(1<<u)
    for u,v in add:
        adj[u]|=1<<v; adj[v]|=1<<u
    return adj

def greedy_add(adj, rng, max_add):
    """Add up to max_add random addable edges sequentially. Returns (adj, added)."""
    added=[]
    for _ in range(max_add):
        cand=addable_edges(adj)
        if not cand: break
        e=rng.choice(cand)
        adj=apply(adj,[],[e]); added.append(e)
    return adj,added

def initial_graph(nt):
    """Best edge-blowup among base22 / M5, plus its core edge set
    (one representative copy of each seed vertex)."""
    best=None
    for name,(ns,es) in [("base22",(22,BASE_EDGES)),("M5",mycielski_graph(5))]:
        b=best_edge_blowup(ns,es,nt)
        if not b: continue
        b=b[0]
        if best is None or b[0]>best[0]:
            n,e=blowup_edge(ns,es,b[1],b[2],b[3],b[4])
            # representative ids: groups in seed order
            reps=[]; nxt=0
            for x in range(ns):
                sz=b[3] if x==b[1] else b[4] if x==b[2] else 1
                reps.append(nxt); nxt+=sz
            core=set()
            eset=set(e)
            for a,bb in es:
                x,y=reps[a],reps[bb]
                core.add((min(x,y),max(x,y)))
            assert core<=eset
            best=(b[0],name,adj_masks(n,e),core)
    return best

def search(nt, seconds=60, seed=0, verbose=False):
    rng=random.Random(seed)
    e0,name,adj,core=initial_graph(nt)
    assert triangle_free(adj) and colorable_fast(adj,4)==False
    best_adj=adj[:]; best_e=e0
    cur_adj=adj[:]; cur_e=e0
    visited={tuple(sorted(edge_list(adj)))}
    stats=dict(iters=0,checks=0,timeouts=0,accepted=0,sideways=0)
    t0=time.time()
    while time.time()-t0<seconds:
        stats['iters']+=1
        frac=(time.time()-t0)/seconds
        temp=0.6*(1-frac)+0.02
        edges=edge_list(cur_adj)
        # proposal: remove r edges (biased: sample, prefer edges whose
        # removal creates many addable pairs), then greedily add r+1
        r=rng.choice([1,1,1,2,2,3])
        sample=rng.sample(edges,min(len(edges),25))
        scored=[]
        for e in sample:
            tmp=apply(cur_adj,[e],[])
            scored.append((len(addable_edges(tmp)),e))
        scored.sort(reverse=True)
        remove=[e for _,e in scored[:r]] if rng.random()<0.7 else rng.sample(edges,r)
        tmp=apply(cur_adj,remove,[])
        tmp,added=greedy_add(tmp,rng,r+1)
        new_e=cur_e-len(remove)+len(added)
        delta=new_e-cur_e
        if delta<0 and rng.random()>math.exp(delta/temp):
            continue
        key=tuple(sorted(edge_list(tmp)))
        if delta<=0 and key in visited:
            continue
        # colourability: safe if a trusted core survives intact
        if core is None or any(e in core for e in remove):
            stats['checks']+=1
            col=colorable_fast(tmp,4,node_limit=200000)
            if col is None:
                stats['timeouts']+=1; continue
            if col:
                continue
            core=None  # old core broken; force exact checks henceforth
        assert triangle_free(tmp)
        cur_adj,cur_e=tmp,new_e
        visited.add(key); stats['accepted']+=1
        if delta==0: stats['sideways']+=1
        if new_e>best_e:
            best_e=new_e; best_adj=tmp[:]
            if verbose: print(f"  n={nt} new best {best_e} (formula {formula(nt)}) t={time.time()-t0:.1f}s")
        # restart from best occasionally
        if rng.random()<0.002:
            cur_adj,cur_e=best_adj[:],best_e
    return best_e,best_adj,stats,name,e0

if __name__=="__main__":
    import sys
    nt=int(sys.argv[1]); secs=float(sys.argv[2]) if len(sys.argv)>2 else 60
    seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
    best_e,best_adj,stats,name,e0=search(nt,secs,seed,verbose=True)
    print(f"n={nt} init={e0}({name}) best={best_e} formula={formula(nt)} diff={best_e-formula(nt)} stats={stats}")
    print("edges:",edge_list(best_adj))
    assert triangle_free(best_adj)
    print("not4colourable:",colorable_fast(best_adj,4)==False)
