from fractions import Fraction
from math import gcd

def is_prime(n):
    if n < 2: return False
    i = 2
    while i*i <= n:
        if n % i == 0: return False
        i += 1 if i == 2 else 2
    return True

def primes_upto(N):
    sieve = [True]*(N+1); sieve[0]=sieve[1]=False
    for i in range(2,int(N**.5)+1):
        if sieve[i]:
            for j in range(i*i,N+1,i): sieve[j]=False
    return [i for i,v in enumerate(sieve) if v]

# 1) triple enumeration from the two inequalities, no assumed list
triples=[]
for p1 in primes_upto(200):
    for p2 in primes_upto(200):
        if p2<=p1: continue
        for p3 in primes_upto(500):
            if p3<=p2: continue
            prod=Fraction(1)
            for p in (p1,p2,p3): prod*=Fraction(p+1,p-1)
            if prod<2 and prod*Fraction(p3+3,p3+1)>=2:
                triples.append((p1,p2,p3))
print("triples:",triples)

sols=[]
for (p1,p2,p3) in triples:
    prod=Fraction(1)
    for p in (p1,p2,p3): prod*=Fraction(p+1,p-1)
    t=Fraction(2)/prod
    p4=Fraction(t+1,t-1)
    print((p1,p2,p3),"p4=",p4)
    if p4.denominator==1 and int(p4)>p3 and is_prime(int(p4)):
        sols.append(p1*p2*p3*int(p4))
print("solutions:",sorted(sols))

# 2) independent brute force to 300000: squarefree, omega=4, sigma=2phi
N=300000
omega=[0]*(N+1); sqf=[True]*(N+1); sigma=[1]*(N+1); phi=list(range(N+1))
for p in primes_upto(N):
    for m in range(p,N+1,p):
        omega[m]+=1; phi[m]-=phi[m]//p
    pp=p*p
    if pp<=N:
        for m in range(pp,N+1,pp): sqf[m]=False
# sigma via divisor sieve (exact, independent)
sigma=[0]*(N+1)
for d in range(1,N+1):
    for m in range(d,N+1,d): sigma[m]+=d
brute=[n for n in range(2,N+1) if sqf[n] and omega[n]==4 and sigma[n]==2*phi[n]]
print("brute<=300000:",brute)
assert sorted(sols)==brute
print("OK")
