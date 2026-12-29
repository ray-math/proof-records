def concat(x,y): return x*10**len(str(y))+y
b=[1,2,3,4,5,6]
k=0
while len(b)<200:
    b += [10*2**k, 8*2**k]; k+=1
assert len(set(b))==len(b)
for n in range(len(b)-2):
    assert concat(b[n+1],b[n+2])%b[n]==0, n
# forcing checks: multiples argument
for k in range(12):
    # odd step: prev pair (10*2^k, 8*2^k), x must be multiple of 10*2^k
    for x in range(1,10*2**(k+1)):
        if x in b: continue
        assert concat(8*2**k,x)%(10*2**k)!=0 or x%(10*2**k)==0
    # even step
    for x in range(1,8*2**(k+1)):
        if x in b: continue
        assert concat(10*2**(k+1),x)%(8*2**k)!=0 or x%(8*2**k)==0
print("ok", b[:14])
