# A380756 adversarial verification

Date: 2026-12-29. Subject: proof.md, verify.py.
Scope: this assumes the definitions as stated in proof.md (z = the number of zeros in the binary expansion, a(n) = the smallest unused positive integer m with
gcd(m,n)=1 and z(m)=z(n)). Agreement with the original OEIS definition and
novelty are outside the scope of this verification.

## Conclusion

All three formulas are correct. However, proof.md as written has gaps: one false
sentence in the introduction, two kinds of omitted justification, and one incorrect citation in case (iv).
All of them can be filled, and (iv) can be deleted outright. With the repair arguments below inserted, it is a complete paper proof.

## 1. Existence of candidates (m_t) — passes, with two minor caveats

m_t = (2^t-1)2^(z+1)+1, t a positive multiple of φ(u), n=2^e·u (u odd).

- Zero count: (2^t-1) consists of t ones; multiplying by 2^(z+1) appends z+1 zeros,
  and +1 changes only the last zero to a one (no carry). The result is 1^t 0^z 1, so
  z(m_t)=z. The case z=0 also works, giving 1^t1 with 0 zeros. t>=1 is essential and is
  guaranteed by "positive multiple", since t>=φ(u)>=1. Passes.
- gcd: since u is odd, gcd(2,u)=1, and by Euler 2^t≡1 (mod u),
  so m_t≡1 (mod u) and gcd(m_t,u)=1. m_t is odd ((2^t-1)2^(z+1) is even),
  so it is also coprime to 2^e. Hence gcd(m_t,n)=1. Passes.
  Caveats: if u=1 then φ(1)=1 and the congruence mod 1 holds trivially, but the text does not
  mention this. Also, the intermediate expression "m_t ≡ 2^(z+1)-1..." in the text is a
  leftover of a wrong formula that was written and then deleted, and should be removed (the correct formula after it is right).
- Infinitude: as t grows, m_t strictly increases, giving infinitely many distinct candidates.
  At step n only finitely many values have been used, so an unused candidate remains.
  That is, a is defined for all n. Passes.

This was also checked numerically: for n<2000 and t=φ(u),2φ(u),3φ(u), the conditions z(m_t)=z(n),
gcd=1, oddness, and increase were verified exhaustively.

## 2. Case analysis in the general lemma — conclusion correct, gaps in the text

Checking the premises: that a is a total function (from the infinitude of candidates above) and that its values are distinct (injectivity) follow
immediately from the definition, but the text does not state this explicitly. Both are needed in the two places below.

- The introductory claim "if s has appeared as a value, its preimage is smaller than s": **false.**
  Counterexample: in the actual sequence a(5)=2, so the preimage of s=2 is 5>s. Even with the parenthetical caveat,
  this sentence itself must be deleted. Fortunately, the subsequent case analysis does not actually depend on it (see the repair below).
- (i) j<s, s=a(j): from the inductive hypothesis a(a(j))=j we get a(s)=j and a(a(s))=s. Passes.
- (ii) s has not appeared, m=a(s)<s: at step m, s is unused (if s had appeared at some j<m<s,
  that would be an appearance before s, a contradiction) and R(m,s) holds by symmetry, so a(m)<=s.
  If a(m)=t<s, then since m<s the inductive hypothesis gives a(t)=a(a(m))=m, i.e. m already
  appeared at index t<s, contradicting a(s)=m (the choice of an unused value). Passes.
  However, the text omits the justification for "a(t)=m" (applying the inductive hypothesis to m).
- (iii) s has not appeared, m>s: in the subcase s<j<m, a(j)=s of the key claim "s has not appeared before index m either", the passage asserting that "j is an unused candidate at step s"
  has no justification. If j had appeared at some i<s (a(i)=j), the inductive hypothesis would give
  a(j)=i, but a(j)=s, so i=s, a contradiction — this one line is needed.
  Also, when t=a(m)<s, the claim "a(t)=m" lacks justification: since t<s, the inductive hypothesis gives
  a(a(t))=t, and a(m)=t, so injectivity gives a(t)=m (the inductive hypothesis cannot be applied
  directly to m, since m>s). Inserting these two lines makes it pass.
- The case m=s: it is in neither (ii) nor (iii), and is handled by the j=s case of (iv).
  It is not missing, but the arrangement is confusing.
- (iv): **unnecessary, and the citation is wrong.** If (i) does not hold, (ii)+(iii)+m=s already finish the proof.
  Moreover, "if m<j, the argument of (ii)" is wrong: (ii) requires m<s, but s<m<j is possible,
  and then it is case (iii). The claim a(s)<=j also needs the same justification that j is unused, as above. All of (iv) should be deleted.

### Repaired argument (replacement for the case analysis)

Strong induction, m=a(s). If s=a(j) for some j<s, we are done by (i). Otherwise s has not appeared
before index s. If m=s we are done. We show s has not appeared before index m either:
if a(j)=s for some j<m, then j<s contradicts the assumption and j=s contradicts m≠s, while
if s<j<m then j is unused before s (if it had appeared, a(i)=j for some i<s, and the inductive hypothesis gives
a(j)=i=s, a contradiction) and R(s,j) holds, so m=a(s)<=j<m, a contradiction. Hence at step m,
s is an unused candidate, so a(m)<=s. If a(m)=t<s, the inductive hypothesis gives a(a(t))=t=a(m), and
injectivity gives a(t)=m, so m appeared at t<s, a contradiction. Therefore a(m)=s. ∎

The self-inverse property of the greedy sequence was also checked numerically for 30 random symmetric relations (with infinitude of candidates guaranteed by fully connecting a tail interval), with no counterexample.

## 3. Boundary formulas — pass, justification of minimality needs supplementing

- z(2^k)=k, and candidates are odd m with z(m)=k. The text merely asserts that the minimum is 2^(k+1)+1
  (binary 1 0^k 1). Justification: since k>=1, m≠1, and if the binary length is L, then the leading 1 and the trailing 1 (m odd) are in different positions
  and there are k zeros, so L>=k+2 and m>=2^(L-1)+1>=2^(k+1)+1. Equality holds only for that pattern.
- Non-appearance: if a(j)=2^(k+1)+1 for some j<2^k, then z(j)=k, but j<2^k has binary length at most k,
  so z(j)<=k-1. Contradiction. Passes. Hence that value is the smallest unused candidate, so a(2^k)=2^(k+1)+1.
- Third formula: from the self-inverse property, a(2^(k+1)+1)=2^k (k>=1), and reindexing gives
  a(2^k+1)=2^(k-1) for k>1. Passes.
- The ranges are sharp: for k=0, a(1)=1≠3, and for the third formula with k=1, a(3)=7≠1, so the conditions k>=1 and k>1 cannot be widened.

## 4. verify.py — results correct, limits on the scope of the checks

Original run: first terms 1,5,7,9,2,11,3,17,4,19, 0 violations, boundary formulas ok,
max a(n)/n=2.5.

Points of attack:
- The candidate bucket is truncated at m<=4N=200000, and if nothing is found, a[n]=0
  silently remains. However, in that case a[a[n]]=a[0]=0≠n, so it would be caught as a violation;
  hence the "0 violations" in this run guarantees a posteriori that the cap was never hit.
  Still, an assert a[n]!=0 should be added.
- The self-inverse check is performed only for n with a(n)<=N. Cases with a(n)>50000 are unchecked
  (for the count, see the independent reimplementation below). The "exhaustive for n<=50000" in proof.md
  needs this caveat to be accurate (it is present in a parenthesis in the text).
- Injectivity, that R holds, and minimality are not checked directly, but are guaranteed by construction.

This was confirmed with two independent reimplementations.
- A simple scan without buckets (checking all m=1,2,..., with z computed by the recurrence
  z(2m)=z(m)+1, z(2m+1)=z(m)) for n<=3000: first terms agree.
- A C reimplementation (z = bit length − popcount, its own gcd) for n<=120000:
  first terms agree, 0 duplicates, 0 violations of R, boundary formulas hold for k<=16.
  Among n<=50000 there are 4825 cases with a(n)>50000 (max a(n)=98305), so it is correct that the
  original verify.py did not check these 4825 cases, and the extended computation confirmed 0 violations of the self-inverse property for all n<=50000.
  For n<=120000 as well, there are 0 violations in the cases with a(n)<=120000 (11779 unchecked).

## Final verdict

- Self-inverse property and boundary formulas: with the repaired argument incorporated, a complete paper proof.
- Fixes needed: delete the false introductory sentence, delete (iv), add the two lines justifying unusedness / a(t)=m,
  add the justification of boundary minimality, delete the erroneous intermediate formula for m_t, and add the u=1 caveat.
- The scope statement that permutativity is not claimed should be kept as in the text.
