# Liu Conjecture 6.1 B branch — Numerical Verification and Candidate Digit-Splitting Collapse Identities

Date checked: 2026-12-29. Code: `numeric.py` (full text included below, runs in about 3 seconds).

## Summary of conclusions

- The explicit formula \(u_{np}\equiv u_n+\frac32p^2n^2u_{n-1}\bigl(\frac p3\bigr)B_{p-2}(1/3)\pmod{p^3}\) **passed in all 2,640 cases** for primes \(5\le p\le199\), \(n=1,\dots,60\) (0 counterexamples). This includes cases where \(n\) is a multiple of \(p\).
- In the digit splitting \(K=pk+t\), I obtained the band structure \(c=\lceil 3t/p\rceil\in\{1,2,3\}\) and the expansions, and confirmed that the \(k\)-sum collapse reduces to **a single exact identity \(\sum_k (n-3k)T(n,k)=3nu_{n-1}\)**
  (the \(a^2\) coefficient vanishes by the \(t\)-identity T3 below, so no collapse of \(\sum a^2T\) is needed).
- The remaining proof task separates exactly into three \(t\)-sum identities **T1·T2·T3**. All three were checked numerically over a wide range
  (T1·T3: all \(p\le997\); T2: Bernoulli directly for \(p\le199\), equivalent form for \(p\le997\)).
  Since expansions + T1–T3 ⇒ the conjecture, the proof reduces to proving these three \(t\)-identities. (T1–T3 themselves are not proved here — numerical candidates.)

## Definitions

\[
u_n=\sum_{k\le n/3}(-1)^k3^{\,n-3k}\binom{n}{3k}\binom{3k}{k}\binom{2k}{k}
=\sum_k T(n,k),\qquad
T(n,k)=(-1)^k3^{\,n-3k}\frac{n!}{(n-3k)!(k!)^3}
\]
(Second form: \(\binom{n}{3k}\binom{3k}{k}\binom{2k}{k}=n!/((n-3k)!(k!)^3)\)). \(p\ge5\) prime, \(n\ge1\),
\(a:=n-3k\). \(\bigl(\frac p3\bigr)=+1\ (p\equiv1\bmod3)\), \(-1\ (p\equiv2\bmod3)\).
\(B_{p-2}(1/3)\) is computed as a mod \(p\) value (Bernoulli recurrence; \(B_j\in\mathbb Z_{(p)}\) for \(j\le p-2\)).
\(p=3\) does not hold (e.g. \(n=1\), \(u_3-u_1=18\not\equiv0\bmod27\)). \(p\ge5\) is essential.

## 1. Wide-range verification of the explicit formula

\(u_m\bmod p^3\) is computed exactly via \(p\)-free factorials (separating the \(p\) factors from \(m!\)).

| Check | Range | Result |
|---|---|---|
| Explicit formula mod \(p^3\) | primes \(5\le p\le199\), \(n=1..60\) (2,640 cases) | 0 failures |
| sharpness: same formula mod \(p^4\) (\(B\) mod \(p^2\)) | \(5\le p\le47\), \(n=1..20\) (260 cases) | \(v_p(\text{diff})=3\): 238, \(\ge4\): 22 |

That is, it does not in general extend to mod \(p^4\), and the \(p^2\) coefficient genuinely exists.

## 2. Digit-splitting expansion

Split the summation index of \(u_{np}\) as \(K=pk+t\ (0\le t<p)\). Setting \(F(m):=\prod_{j\le m,\,p\nmid j}j\),
for \(t\ge1\), \(c:=\lceil 3t/p\rceil\), \(s:=3t-(c-1)p\), we have the **exact ratio formula**

\[
\frac{T(np,pk+t)}{T(n,k)}
=(-1)^{(p-1)k+t}3^{\,a(p-1)-3t}p^{c}\,
\frac{F(np)}{F(pk+t)^3}\cdot\frac{a^{\underline c}}{F((a-c)p+p-s)},
\qquad a^{\underline c}=a(a-1)\cdots(a-c+1)
\]
(If \(3K\le np\), then \(a\ge c\)). Since the \(F\)'s are \(p\)-units, \(v_p(T(np,pk+t)/T(n,k))=c+v_p(a^{\underline c})\) exactly.
Bands: \(c=1\iff 3t<p\), \(c=2\iff p<3t<2p\), \(c=3\iff 2p<3t\) (the last vanishes mod \(p^3\)).

Inserting \(F(mp+r)\equiv((p-1)!)^m r!(1+mpH_r)\pmod{p^2}\), \(F(mp)\equiv((p-1)!)^m\pmod{p^3}\) (\(p\ge5\):
using Wolstenholme \(H_{p-1}\equiv0\bmod p^2\), etc.) and \(H_{p-s}\equiv H_{s-1}\pmod p\):

- **Leading term** (common to \(c=1,2,3\)):
  \(\displaystyle \frac{T(np,pk+t)}{T(n,k)}\equiv -p^{c}\,a^{\underline c}\,
  \frac{(s-1)!}{3^{3t}(t!)^3}\pmod{p^{c+1}}\).
- **Diagonal** \(t=0\): \(\displaystyle \frac{T(np,pk)}{T(n,k)}\equiv 3^{\,a(p-1)}\pmod{p^3}\).
- **Next term in the \(c=1\) band**: setting \(\alpha_t:=\dfrac{(3t-1)!}{3^{3t}(t!)^3}\) (\(3t<p\)), \(q_3:=\dfrac{3^{p-1}-1}{p}\bmod p\),
  \[
  \frac{T(np,pk+t)}{T(n,k)}\equiv -pa\alpha_t\Bigl[1+p\bigl(a(q_3-H_{3t-1})-3kH_t\bigr)\Bigr]\pmod{p^3}.
  \]
  (The Wilson quotient term cancels.)

Numerical check (exact rational computation, primes \(p\le31\), \(n\le20\), including \(n>p\)):
band leading term + valuation 10,220 cases, diagonal 747 cases, \(c=1\) expansion 3,619 cases — 0 failures.

## 3. \(k\)-sum collapse

Exact identity (one-line proof: since \(T(n,k)=\frac{3n}{a}T(n-1,k)\), we have \(aT(n,k)=3nT(n-1,k)\)):

\[
M_1:=\sum_k a\,T(n,k)=3n\,u_{n-1}.
\]
As an auxiliary, \(M_2:=\sum_k a^2T(n,k)=3nu_{n-1}+9n(n-1)u_{n-2}\) (\(n\ge2\); from \(a(a-1)T(n,k)=9n(n-1)T(n-2,k)\))
also holds exactly, but below it is **not needed**. Only \(3ak=na-a^2\) (\(k=(n-a)/3\)) is used.
Both identities were confirmed by exact computation for \(n=1..80\).

Collecting the expansions (\(3^{p-1}=1+pq_3+p^2r_3\), \(r_3\) the second Fermat quotient of \(3\)):

\[
u_{np}-u_n\equiv p\,(q_3-S_1)M_1+p^2\Bigl\{\bigl[r_3-\tfrac{q_3^2}{2}-\beta-\sigma_1+nS_1'\bigr]M_1
+\bigl[-\tfrac{q_3^2}{2}+\beta+S_1H-S_1'\bigr]M_2\Bigr\}\pmod{p^3},
\]
where the t-sums are
\[
S_1=\sum_{3t<p}\alpha_t,\quad
S_1'=\sum_{3t<p}\alpha_tH_t,\quad
S_1H=\sum_{3t<p}\alpha_tH_{3t-1},\quad
\beta=-\sum_{p<3t<2p}\frac{(3t-p-1)!}{3^{3t}(t!)^3},\quad
\sigma_1=\frac{S_1-q_3}{p}\bmod p .
\]
(Caution on the \(\sigma_1\) term: \(S_1\equiv q_3\) holds only mod \(p\), so it is easy to miss the \(p^2\)-place contribution of \(pS_1\).)

## 4. Candidate t-sum identities T1·T2·T3 (numerically checked, proof incomplete)

- **T1** \(S_1\equiv q_3+p\bigl(r_3-\frac{q_3^2}{2}-\beta\bigr)\pmod{p^2}\)
  (in particular \(S_1\equiv q_3\pmod p\): the \(p\) place vanishes). Equivalent form: \(S_1+p\beta\equiv q_3+p(r_3-q_3^2/2)\pmod{p^2}\),
  i.e. the truncated value of the full-range \(\sum_{1\le t<p}\alpha_t\) (in band2, \(\alpha_t/p\equiv-(3t-p-1)!/(3^{3t}(t!)^3)\)).
- **T2** \(S_1'\equiv\frac12\bigl(\frac p3\bigr)B_{p-2}(1/3)\pmod p\).
  Equivalent forms checked numerically: \(S_1'\equiv\sum_{j=1}^{p-1}\binom{2j}{j}/j^2\) (the sum in Liu Lemma 3.2)
  \(\equiv H_{\lfloor p/3\rfloor}^{(2)}=\sum_{j\le p/3}1/j^2\pmod p\).
- **T3** \(S_1H-S_1'+\beta-\frac{q_3^2}{2}\equiv0\pmod p\) (vanishing of the \(M_2\) coefficient).

Verification: T1·T3 for all primes \(5\le p\le997\) (166 primes), T2 by direct Bernoulli computation for all \(5\le p\le199\),
and the two equivalent forms for all \(p\le997\) passed.

**Conditional implication**: T1 ⇒ vanishing of the \(p\) term and \(\sigma_1=r_3-q_3^2/2-\beta\); T3 ⇒ the \(M_2\) coefficient is 0.
Then the \(p^2\) coefficient is only \(nS_1'M_1=3n^2S_1'u_{n-1}\), which by T2 becomes the target formula
\(\frac32n^2u_{n-1}\bigl(\frac p3\bigr)B_{p-2}(1/3)\).

Hint for a proof route (heuristic): \(\alpha_t=\frac1{3t}\cdot\frac{(3t)!}{(t!)^327^t}\) and
\(\sum_t\frac{(3t)!}{(t!)^327^t}z^t={}_2F_1(\frac13,\frac23;1;z)\), so \(S_1,S_1',S_1H\) are
\(p\)-adic truncations of a hypergeometric integral with a logarithmic singularity at \(z=1\). T1 reads as the log coefficient (\(q_3,r_3\)),
T2 as the constant term (Bernoulli), and T3 as the compatibility condition between the two. Aiming at T1–T3 via a Dwork/Gross–Koblitz-type
\(\Gamma_p\) expansion or an \(\alpha_t\) recurrence + summation by parts (creative telescoping) is natural.

## Code (full text of `numeric.py`)

```python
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
```

## Run results

```
[explicit mod p^3] primes 5..199, n=1..60: 2640 cases, failures=0 []
[sharpness mod p^4] primes 5..47, n=1..20: 260 cases, v_p(diff)=3: 238, v>=4: 22
[band leading+valuation] p<=31,n<=20: 10220 cases, failures=0
[diagonal mod p^3]       p<=31,n<=20: 747 cases, failures=0
[c=1 band mod p^3]       p<=31,n<=20: 3619 cases, failures=0
[t-identities T1,T3] primes 5..997: 166 primes, failures T1=0, T3=0
[t-identity T2] S1'=(1/2)(p/3)B mod p, primes 5..199: failures=0; S1'=Liu-sum=H_floor(p/3)^(2) mod p, primes 5..997: failures=0,0
[k-sums exact] n=1..80: sum a*T=3n*u_(n-1) failures=0; sum a^2*T=3n*u_(n-1)+9n(n-1)u_(n-2) failures=0
```
