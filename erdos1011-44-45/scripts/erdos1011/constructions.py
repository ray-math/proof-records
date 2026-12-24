"""Lower-bound constructions for M_5(n), n=25..46.

Two edge blow-ups (replace an edge's endpoints u,v by independent sets
of sizes U,V; all other vertices single):
  * base22: 22-vertex 72-edge extremal graph (Goedgebeur catalogue,
    via Formal Conjectures), edge (6,8): a=7,b=6,c=7,e_rest=58.
  * M5: Mycielski graph M_5 (23 vertices, 71 edges), edge (21,22)
    (shadow of root's neighbour / root): a=5,b=10,c=6,e_rest=55,
    giving exactly floor((n-6)^2/4)+5 for n>=27.
Here a=#neighbours of u excl. v, b=#neighbours of v excl. u,
c=#vertices adjacent to neither, e_rest=edges among the rest.
Edges of blow-up = U*V + a*U + b*V + e_rest, U+V=n-|seed|+2.
Blow-up contains the seed (one copy of each vertex) and maps
homomorphically onto it, so triangle-freeness and chi>=5 are inherited;
both are also verified directly below (exact DSATUR, twin-reduced).
"""
from core import (BASE_EDGES, adj_masks, triangle_free, formula,
                  mycielski_graph, best_edge_blowup, blowup_edge)
from coloring import colorable_fast

def main():
    seeds=[("base22",(22,BASE_EDGES)),("M5",mycielski_graph(5))]
    for name,(ns,es) in seeds:
        adj=adj_masks(ns,es)
        assert triangle_free(adj) and colorable_fast(adj,4)==False, name
        print(f"seed {name}: {ns} vertices, {len(es)} edges, "
              f"triangle-free, not 4-colourable")
    print(f"{'n':>3} {'found':>6} {'formula':>8} {'diff':>5}  construction")
    for nt in range(25,47):
        best=None
        for name,(ns,es) in seeds:
            b=best_edge_blowup(ns,es,nt)[0]
            if best is None or b[0]>best[0]:
                best=(b[0],name,ns,es,b)
        found,name,ns,es,b=best
        n,e=blowup_edge(ns,es,b[1],b[2],b[3],b[4])
        assert n==nt and len(e)==found
        adj=adj_masks(n,e)
        assert triangle_free(adj), nt
        assert colorable_fast(adj,4)==False, nt
        print(f"{nt:>3} {found:>6} {formula(nt):>8} {found-formula(nt):>+5}  "
              f"{name} edge=({b[1]},{b[2]}) U={b[3]} V={b[4]}")

if __name__=="__main__":
    main()
