import ProofLab.Erdos1011PricingLPSemantic

/- Extract a numerical row-price bound from the semantic LP premise.
   The candidate-price lookup need not trust any optimization algorithm. -/

theorem erdos1011_lpKilled_nonneg (s ell : Nat) (E : Nat → Nat → Bool)
    (I : Nat) : 0 ≤ erdos1011LPKilled s ell E I := by
  unfold erdos1011LPKilled erdos1011LPInd
  split <;> omega

theorem erdos1011_lp_price_sum_le (s ell R J a b : Nat)
    (E : Nat → Nat → Bool) (U : List Nat) :
    (U.map (fun I => (erdos1011Residue R J a b I : Int) *
      (1 - erdos1011LPKilled s ell E I))).sum ≤
    ((U.map (erdos1011Residue R J a b)).sum : Int) := by
  induction U with
  | nil => simp
  | cons I U ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have h1 : 1 - erdos1011LPKilled s ell E I ≤ 1 := by
      have hn := erdos1011_lpKilled_nonneg s ell E I
      omega
    have hmul := mul_le_mul_of_nonneg_left h1
      (Int.natCast_nonneg (erdos1011Residue R J a b I))
    rw [mul_one] at hmul
    omega

theorem erdos1011_lp_price_bound {s ell alpha allow emax R J t a b : Nat}
    {E : Nat → Nat → Bool}
    (hedge : ((erdos1011CandPairs s ell).countP
      (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hprice :
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16 (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse s ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled s ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs s ell).countP
          (fun e => E e.1 e.2) : Int))) :
    2 * (allow : Int) + 2 * t ≤
      (erdos1011Row (erdos1011CapUniverse s ell alpha) R J a b : Int) +
      2 * emax := by
  have hsum := erdos1011_lp_price_sum_le s ell R J a b E
    (erdos1011CapUniverse s ell alpha)
  rw [erdos1011_row_eq, Nat.cast_add]
  simp only [Nat.cast_mul, Nat.cast_add] at hprice ⊢
  omega

#print axioms erdos1011_lp_price_bound
