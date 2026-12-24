"""Exhaustive remove-2-add-3 check from the initial blow-up graph."""
import itertools, sys, time
from core import triangle_free, formula
from coloring import colorable_fast
from search import addable_edges, edge_list, apply, initial_graph

def check(nt):
    e0,name,adj,core=initial_graph(nt)
    edges=edge_list(adj)
    cand=0; chi=0; t0=time.time()
    for remove in itertools.combinations(edges,2):
        tmp=apply(adj,list(remove),[])
        adds=addable_edges(tmp)
        if len(adds)<3: continue
        for triple in itertools.combinations(adds,3):
            cand_adj=tmp; ok=True
            for a in triple:
                if cand_adj[a[0]]&cand_adj[a[1]] or (cand_adj[a[0]]>>a[1])&1:
                    ok=False; break
                cand_adj=apply(cand_adj,[],[a])
            if not ok: continue
            cand+=1
            if colorable_fast(cand_adj,4,node_limit=400000)==False:
                chi+=1
                print("FOUND",nt,remove,triple,edge_list(cand_adj),flush=True)
    print(f"n={nt} init={e0}({name}) remove2add3 candidates={cand} chi-preserving={chi} time={time.time()-t0:.1f}s",flush=True)
    return cand,chi

if __name__=="__main__":
    for nt in [int(x) for x in sys.argv[1:]]:
        check(nt)
