import sys
from ils import ils
from core import formula
lo,hi,secs=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3])
for nt in range(lo,hi+1):
    b,adj,st,name,e0=ils(nt,secs,seed=100+nt)
    print(f"n={nt} init={e0}({name}) best={b} formula={formula(nt)} "
          f"diff={b-formula(nt)} stats={st}",flush=True)
