import math
def primes_upto(N):
    sieve=[True]*(N+1); sieve[0:2]=[False,False]
    for i in range(2,int(N**.5)+1):
        if sieve[i]:
            sieve[i*i::i]=[False]*len(sieve[i*i::i])
    return [i for i,v in enumerate(sieve) if v]
def gen(N):
    a=[0]*(N+1); used=set(); primes=primes_upto(100000)[1:]
    for n in range(1,N+1):
        mm=(n-1).bit_length() if n>1 else 0
        k=(1<<mm)-n
        if k==0: a[n]=n
        else:
            ak=a[k]
            for q in primes:
                if q*ak not in used:
                    a[n]=q*ak; break
        used.add(a[n])
    return a
if __name__=='__main__':
    a=gen(2**18+5)
    plist=primes_upto(500); pidx={p:i+1 for i,p in enumerate(plist)}
    print(a[1:32])
    for j in range(2,16):
        cs=[]
        for s in range(1,12):
            t=2**(j+s)-2**j+1
            if t>=len(a): break
            cs.append(pidx[a[t]//plist[j-1]])
        print(j,plist[j-1],cs)
