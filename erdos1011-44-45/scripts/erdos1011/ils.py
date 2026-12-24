"""Iterated local search: perturb (delete r edges) + random greedy refill
to a maximal triangle-free graph; keep if not 4-colourable (exact check)
and edge count >= current. Also random maximal supergraphs of a core."""
import random, time
from core import adj_masks, triangle_free, formula, BASE_EDGES, mycielski_graph
from coloring import colorable_fast
from search import addable_edges, edge_list, apply, initial_graph

def greedy_refill(adj, rng):
    adj=adj[:]
    while True:
        cand=addable_edges(adj)
        if not cand: return adj
        e=rng.choice(cand)
        adj=apply(adj,[],[e])

def ils(nt, seconds=60, seed=0, verbose=False):
    rng=random.Random(seed)
    e0,name,adj0,core=initial_graph(nt)
    best_e, best_adj = e0, adj0[:]
    cur_e, cur_adj = e0, adj0[:]
    stats=dict(iters=0,chi_ok=0,accepted=0,equal=0)
    seen={tuple(sorted(edge_list(adj0)))}
    t0=time.time()
    while time.time()-t0<seconds:
        stats['iters']+=1
        r=rng.choice([2,3,3,4,5,6,8,10,14,20])
        edges=edge_list(cur_adj)
        remove=rng.sample(edges,min(r,len(edges)))
        tmp=greedy_refill(apply(cur_adj,remove,[]),rng)
        new_e=len(edge_list(tmp))
        if new_e<cur_e-2:
            continue
        if colorable_fast(tmp,4,node_limit=400000)!=False:
            continue
        stats['chi_ok']+=1
        key=tuple(sorted(edge_list(tmp)))
        if new_e>best_e:
            best_e,best_adj=new_e,tmp[:]
            cur_e,cur_adj=new_e,tmp[:]
            stats['accepted']+=1
            if verbose: print(f"  n={nt} new best {best_e} formula {formula(nt)} t={time.time()-t0:.1f}")
        elif new_e>=cur_e and key not in seen:
            cur_e,cur_adj=new_e,tmp[:]
            seen.add(key); stats['accepted']+=1
            if new_e==best_e: stats['equal']+=1
        elif rng.random()<0.01:
            cur_e,cur_adj=best_e,best_adj[:]
    return best_e,best_adj,stats,name,e0

def random_core_supergraph(nt, seed_graph, rng):
    """Embed seed core on first ns vertices, random greedy maximal refill."""
    ns,es=seed_graph
    adj=[0]*nt
    for u,v in es:
        adj[u]|=1<<v; adj[v]|=1<<u
    return greedy_refill(adj,rng)

if __name__=="__main__":
    import sys
    nt=int(sys.argv[1]); secs=float(sys.argv[2]) if len(sys.argv)>2 else 60
    seed=int(sys.argv[3]) if len(sys.argv)>3 else 0
    best_e,best_adj,stats,name,e0=ils(nt,secs,seed,verbose=True)
    print(f"n={nt} init={e0}({name}) best={best_e} formula={formula(nt)} diff={best_e-formula(nt)} stats={stats}")
    print("edges:",edge_list(best_adj))
    assert triangle_free(best_adj) and colorable_fast(best_adj,4)==False
    print("verified triangle-free, not 4-colourable")
