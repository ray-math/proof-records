# Verification for A357963

## Adversarial review

An independent adversarial pass over the proof skeleton found no fatal
gap or circularity. The points it flagged, and where the final proof
addresses them:

1. Lemma 1 needs $\gcd(d,q)=1$ to conclude $d\mid s$ and $s\ge2$;
   stated explicitly.
2. Lemma 2 needs the count of smooth integers to be $o(N)$, not only
   $a(n)=O(n)$; the exponent-vector count is given.
3. Lemma 4 needs the index conditions $t>T$ (so $p\mid a(t-1)$ excludes
   $r=p$), $q$ unused as a term, $r\ne p,q$, and strict increase of
   first-divisibility positions for unboundedness of $a(t+1)$; all are
   stated.
4. The permutation step must forbid $p$ as a selector only after all
   integers $<m$ have occurred; the proof fixes such a time $T$ first,
   then propagates $p$-divisibility backwards and combines Lemmas 3
   and 4.
5. In the selector case, $d$ must be a selector prime attaining the
   minimum, so that $a(n)$ is the least unused multiple of $d$; this
   is the definition used throughout, including Lemma 5.

Edge cases checked: $q=2$ in Lemmas 1 and 5 (the first term divisible
by $2$ is $a(2)=2$ itself, so Lemma 5 is stated for odd $q$ only);
$p=2$ in Lemma 4, where $(p-1)r=r\le M$ still bounds $r$; the fallback
divisor $d=\operatorname{rad}(a(n-1))\ge2$ for $n\ge3$ since terms are
distinct and $a(n-1)\ne1$.

## Numerical check

`verify.py` recomputes the sequence directly from the rule for
200,000 terms. Output on 30 December 2026:

```
terms=200000 prime_terms=9732 largest_prime_term=101611
least_unused=101627 max_term=304833
all checks passed
```

It asserts agreement with the first 27 published terms, distinctness,
increasing prime terms, and increasing first-divisibility order. This
is a sanity check only and is not used in the proof.

## Level

Paper proof. No Lean formalization and no computational certificate
are claimed.
