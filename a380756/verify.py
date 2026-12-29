import math
from collections import defaultdict
N=50000
def z(n): return bin(n)[2:].count('0')
byz=defaultdict(list)
for m in range(1,4*N+1): byz[z(m)].append(m)
used=set(); a=[0]*(N+1)
for n in range(1,N+1):
    for m in byz[z(n)]:
        if m not in used and math.gcd(m,n)==1:
            a[n]=m; used.add(m); break
print(a[1:11])
bad=[n for n in range(1,N+1) if a[n]<=N and a[a[n]]!=n]
print("involution violations:",len(bad))
for k in range(1,16):
    assert a[2**k]==2**(k+1)+1
    if k>1: assert a[2**k+1]==2**(k-1)
print("boundary ok, max a(n)/n:",max(a[n]/n for n in range(1,N+1)))
