#!/usr/bin/env python3
"""Liu Conjecture 6.1, B branch: numeric verification + digit-splitting identities.
u_n = sum_k (-1)^k 3^(n-3k) C(n,3k)C(3k,k)C(2k,k)
    = sum_k (-1)^k 3^(n-3k) n! / ((n-3k)! (k!)^3) =: sum_k T(n,k)
Claim (p>=5 prime, n>=1):
  u_{np} = u_n + (3/2) p^2 n^2 u_{n-1} (p/3) B_{p-2}(1/3)  (mod p^3)
"""
from math import comb, factorial
from fractions import Fraction

def primes_upto(N):
    sieve=[True]*(N+1); sieve[0:2]=[False,False]
    for i in range(2,int(N**.5)+1):
        if sieve[i]:
            sieve[i*i::i]=[False]*len(sieve[i*i::i])
    return [i for i,v in enumerate(sieve) if v]

# ---------- u_m mod p^e via p-free factorials ----------
class FactMod:
    def __init__(self,M,p,e):
        self.p,self.e,self.mod=p,e,p**e
        mod=self.mod
        self.unit=[1]*(M+1); self.vp=[0]*(M+1); iu=[1]*(M+1)
        for i in range(1,M+1):
            x=i; v=0
            while x%p==0: x//=p; v+=1
            iu[i]=x%mod
            self.unit[i]=self.unit[i-1]*iu[i]%mod
            self.vp[i]=self.vp[i-1]+v
        self.invunit=[1]*(M+1)
        self.invunit[M]=pow(self.unit[M],-1,mod)
        for i in range(M,0,-1):
            self.invunit[i-1]=self.invunit[i]*iu[i]%mod
        self.pow3=[1]*(M+1)
        for i in range(1,M+1): self.pow3[i]=self.pow3[i-1]*3%mod
    def u(self,m):
        p,e,mod=self.p,self.e,self.mod; total=0
        for k in range(m//3+1):
            a=m-3*k
            v=self.vp[m]-self.vp[a]-3*self.vp[k]
            if v>=e: continue
            term=(self.unit[m]*self.invunit[a]%mod
                  *pow(self.invunit[k],3,mod)%mod*self.pow3[a]%mod)
            if k%2: term=-term
            total+=term*pow(p,v,mod)
        return total%mod

def bernoulli_poly_mod(p,e=2):
    """B_{p-2}(1/3) mod p^e (e=1 or 2), via Bernoulli recurrence mod p^e.
    Valid since B_j in Z_(p) for j<=p-2 and divisors mm+1<p are units."""
    mod=p**e; m=p-2
    C=[[0]*(p+1) for _ in range(p+1)]
    for i in range(p+1):
        C[i][0]=C[i][i]=1%mod
        for j in range(1,i): C[i][j]=(C[i-1][j-1]+C[i-1][j])%mod
    B=[0]*(m+1); B[0]=1
    for mm in range(1,m+1):
        s=sum(C[mm+1][j]*B[j] for j in range(mm))%mod
        B[mm]=(-s)*pow(mm+1,-1,mod)%mod
    x=pow(3,-1,mod)
    return sum(C[m][j]*B[j]%mod*pow(x,m-j,mod) for j in range(m+1))%mod

def leg_p_3(p): return 1 if p%3==1 else -1   # Legendre (p/3), p>3

# ---------- 1. explicit formula, wide range ----------
def check_explicit():
    tot=fail=0; examples=[]
    for p in primes_upto(199):
        if p<5: continue
        F=FactMod(60*p,p,3); Bp=bernoulli_poly_mod(p,1); leg=leg_p_3(p)
        coeff=3*pow(2,-1,p)%p*leg*Bp%p          # (3/2)(p/3)B mod p
        for n in range(1,61):
            pred=(F.u(n)+p*p*coeff%p**3*(n*n%p)*(F.u(n-1)%p))%p**3
            tot+=1
            if F.u(n*p)!=pred:
                fail+=1; examples.append((p,n))
    print(f"[explicit mod p^3] primes 5..199, n=1..60: {tot} cases, failures={fail} {examples[:5]}")
    # sharpness: same formula mod p^4 (B mod p^2) should usually fail (v=3 exactly)
    tot4=exact3=ge4=0
    for p in primes_upto(47):
        if p<5: continue
        F=FactMod(20*p,p,4); Bp2=bernoulli_poly_mod(p,2); leg=leg_p_3(p)
        coeff2=3*pow(2,-1,p*p)%(p*p)*leg*Bp2%(p*p)
        for n in range(1,21):
            pred=(F.u(n)+p*p*coeff2*(n*n%(p*p))*(F.u(n-1)%(p*p)))%p**4
            d=(F.u(n*p)-pred)%p**4; tot4+=1
            assert d%p**3==0
            if d==0: ge4+=1
            else: exact3+=1
    print(f"[sharpness mod p^4] primes 5..47, n=1..20: {tot4} cases, v_p(diff)=3: {exact3}, v>=4: {ge4}")

# ---------- exact T for band/diagonal/c1 expansions ----------
def T(n,k):
    if k<0 or 3*k>n: return Fraction(0)
    return Fraction((-1)**k*3**(n-3*k)*comb(n,3*k)*comb(3*k,k)*comb(2*k,k))
def vp(x,p):
    if x==0: return 10**9
    v=0;a=abs(x.numerator);b=x.denominator
    while a%p==0: a//=p;v+=1
    while b%p==0: b//=p;v-=1
    return v
def H(m): return sum(Fraction(1,j) for j in range(1,m+1))

def check_bands():
    nb=nd=nc=fb=fd=fc=0
    for p in primes_upto(31):
        if p<5: continue
        q3=((pow(3,p-1,p*p)-1)//p)%p
        for n in range(1,21):
            for k in range(n//3+1):
                a=n-3*k
                # diagonal t=0: T(np,pk)/T(n,k) = 3^{a(p-1)} mod p^3
                nd+=1
                if vp(T(n*p,p*k)/T(n,k)-3**(a*(p-1)),p)<3: fd+=1
                for t in range(1,p):
                    if 3*(p*k+t)>n*p: continue
                    c=(3*t+p-1)//p; s=3*t-(c-1)*p
                    afall=1
                    for i in range(c): afall*=a-i
                    ratio=T(n*p,p*k+t)/T(n,k)
                    lead=Fraction(-afall*factorial(s-1),3**(3*t)*factorial(t)**3)
                    nb+=1
                    if vp(ratio,p)!=c+vp(Fraction(afall),p) or vp(ratio/p**c-lead,p)<1: fb+=1
                    if c==1:  # next order mod p^3
                        corr=a*(q3-H(3*t-1))-3*k*H(t)
                        nc+=1
                        if vp(ratio-p*lead*(1+p*corr),p)<3: fc+=1
    print(f"[band leading+valuation] p<=31,n<=20: {nb} cases, failures={fb}")
    print(f"[diagonal mod p^3]       p<=31,n<=20: {nd} cases, failures={fd}")
    print(f"[c=1 band mod p^3]       p<=31,n<=20: {nc} cases, failures={fc}")

# ---------- 2. t-sum identity candidates ----------
def t_sums(p):
    """alpha_t=(3t-1)!/(3^{3t}(t!)^3), 3t<p. Returns S1 mod p^2, S1',S1H,beta mod p."""
    mod2=p*p
    inv=[0]*(p+1); inv[1]=1
    for i in range(2,p): inv[i]=p-p//i*inv[p%i]%p
    Hmod=[0]*(p+1)
    for i in range(1,p): Hmod[i]=(Hmod[i-1]+inv[i])%p
    fact=[1]*(p+1)
    for i in range(1,p+1): fact[i]=fact[i-1]*i%p
    invfact=[1]*(p+1); invfact[p-1]=pow(fact[p-1],-1,p)
    for i in range(p-1,0,-1): invfact[i-1]=invfact[i]*i%p
    alpha=2*pow(27,-1,mod2)%mod2; S1=S1p=S1H=0; t=1
    while 3*t<p:
        S1=(S1+alpha)%mod2
        am=alpha%p
        S1p=(S1p+am*Hmod[t])%p
        S1H=(S1H+am*Hmod[3*t-1])%p
        # alpha_{t+1}/alpha_t = t(3t+1)(3t+2)/(9(t+1)^3)
        alpha=alpha*(t*(3*t+1)*(3*t+2)%mod2)%mod2*pow(9*(t+1)**3,-1,mod2)%mod2
        t+=1
    beta=0; inv3=pow(3,-1,p)
    for t in range(1,p):
        if p<3*t<2*p:
            beta=(beta-fact[3*t-p-1]*pow(invfact[t],3,p)%p*pow(inv3,3*t,p))%p
    return S1,S1p,S1H,beta

def check_t_identities():
    tot=f1=f3=f2=fLiu=fH=0
    for p in primes_upto(997):
        if p<5: continue
        S1,S1p,S1H,beta=t_sums(p)
        val=pow(3,p-1,p**3); q3=((val-1)//p)%p; r3=((val-1-p*q3)//(p*p))%p
        inv2=pow(2,-1,p); tot+=1
        # (T1) S1 = q3 + p*(r3 - q3^2/2 - beta)  (mod p^2)
        if S1!=(q3+p*((r3-q3*q3*inv2-beta)%p))%(p*p): f1+=1
        # (T3) S1H - S1' + beta - q3^2/2 = 0 (mod p)   [a^2-coefficient cancellation]
        if (S1H-S1p+beta-q3*q3*inv2)%p: f3+=1
        # (T2) cross-check vs Liu sum sum_j C(2j,j)/j^2 (Lemma: = (1/2)(p/3)B_{p-2}(1/3))
        c=1; liu=0
        for j in range(1,p):
            c=c*2*(2*j-1)%p*pow(j,-1,p)%p if j>1 else 2
            # c = C(2j,j) mod p
            liu=(liu+c*pow(j,-2,p))%p
        if S1p!=liu: fLiu+=1
        if S1p!=sum(pow(j,-2,p) for j in range(1,p//3+1))%p: fH+=1
        if p<=199:  # (T2) vs Bernoulli directly
            rhs=inv2*leg_p_3(p)*bernoulli_poly_mod(p,1)%p
            if S1p!=rhs: f2+=1
    print(f"[t-identities T1,T3] primes 5..997: {tot} primes, failures T1={f1}, T3={f3}")
    print(f"[t-identity T2] S1'=(1/2)(p/3)B mod p, primes 5..199: failures={f2}; "
          f"S1'=Liu-sum=H_floor(p/3)^(2) mod p, primes 5..997: failures={fLiu},{fH}")

# ---------- 3. k-sum collapse (exact) ----------
def check_k_sums():
    def u(n): return sum(T(n,k) for k in range(n//3+1))
    f1=f2=0
    for n in range(1,81):
        M1=sum((n-3*k)*T(n,k) for k in range(n//3+1))
        if M1!=3*n*u(n-1): f1+=1
        if n>=2:
            M2=sum((n-3*k)**2*T(n,k) for k in range(n//3+1))
            if M2!=3*n*u(n-1)+9*n*(n-1)*u(n-2): f2+=1
    print(f"[k-sums exact] n=1..80: sum a*T=3n*u_(n-1) failures={f1}; "
          f"sum a^2*T=3n*u_(n-1)+9n(n-1)u_(n-2) failures={f2}")

if __name__=="__main__":
    check_explicit(); check_bands(); check_t_identities(); check_k_sums()
