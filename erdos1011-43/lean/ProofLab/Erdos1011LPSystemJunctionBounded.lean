import ProofLab.Erdos1011PricingLPSemanticBounded

theorem erdos1011_lp_false_of_bounded_conditions_and_system
    {s ell alpha allow emax ext R J t : Nat}
    (hs : s ≤ 10) (hell : 5 ≤ ell) (hells : ell ≤ s)
    {E : Nat → Nat → Bool} {F : List Nat}
    (htri : ∀ a b c : Nat, a < b → b < c → c < s →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int))
    (halpha : ∀ S : Nat, S < 2 ^ s → erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int))
    (hedge : ((erdos1011CandPairs s ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hext1 : ext = 1 → ∀ e ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → E e.1 e.2 = false)
    (hext2 : ext = 2 → ∀ e ∈ erdos1011CandPairs s ell,
      ∀ f ∈ erdos1011CandPairs s ell,
      ell ≤ e.1 → ell ≤ f.1 → e.1 < f.1 →
      e.1 ≠ f.1 → e.1 ≠ f.2 → e.2 ≠ f.1 → e.2 ≠ f.2 →
      ¬ (E e.1 e.2 = true ∧ E f.1 f.2 = true))
    (hprice : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16
            (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse s ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled s ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs s ell).countP
          (fun e => E e.1 e.2) : Int)))
    (hj : ∀ e ∈ erdos1011CandPairs s ell,
      J.testBit e.1 → J.testBit e.2 → E e.1 e.2 = false)
    (hclose : E 0 (ell - 1) = false)
    (hrainbow : ∀ col ∈ erdos1011ColouringLists s,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      ((erdos1011CapUniverse s ell alpha).filter
          (fun I => erdos1011IsRainbowMask s I col)) ≠ [] →
      1 ≤ (((erdos1011CandPairs s ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        (((erdos1011CapUniverse s ell alpha).filter
            (fun I => erdos1011IsRainbowMask s I col)).map
          (fun I => 1 - erdos1011LPKilled s ell E I)).sum)
    (hcover : 2 ≤ t →
      (((erdos1011CoverCandidates s ell alpha R).countP
          (fun I => I ∈ F) : Int) ≤ (t : Int) - 1) ∧
      (∀ I ∈ erdos1011CoverCandidates s ell alpha R,
        I ∈ F → erdos1011LPKilled s ell E I = 0) ∧
      (∀ v : Nat, v < s → ¬ R.testBit v →
        ∃ I ∈ erdos1011CoverCandidates s ell alpha R,
          I ∈ F ∧ I.testBit v) ∧
      (∀ col ∈ erdos1011ColouringLists s,
        ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!)
          = true) →
        (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
          = true) →
        ((erdos1011CapUniverse s ell alpha).filter
            (fun I => erdos1011IsRainbowMask s I col)) ≠ [] →
        1 ≤ ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ R) ≠ 0)).countP
              (fun I => I ∈ F) : Int) +
          (((erdos1011CandPairs s ell).filter (fun e =>
              col[e.1]! == col[e.2]!)).countP
                (fun e => E e.1 e.2) : Int) +
          ((((erdos1011CapUniverse s ell alpha).filter
              (fun I => erdos1011IsRainbowMask s I col)).filter
            (fun I => I &&& ((2 ^ s - 1) ^^^ R) = 0)).map
            (fun I => 1 - erdos1011LPKilled s ell E I)).sum))
    (hclosed : ∀ x : Nat → Int,
      (∀ r ∈ erdos1011LPRows s ell alpha allow emax ext R J t, r.Satisfies x) →
      (∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1) →
      (∀ r ∈ erdos1011LPRows s ell alpha allow emax ext R J t,
        ∀ p ∈ r.coeffs, p.1 < 4096) → False) : False := by
  have hrows := erdos1011_lpValuation_satisfies_rows_bounded hs hell hells
    htri halpha hedge hext1 hext2 hprice hj hclose hrainbow hcover
  exact hclosed (erdos1011LPValuation s ell E F)
    (fun r hr => (hrows r hr).1)
    erdos1011_lpValuation_bounds
    (fun r hr => (hrows r hr).2)

#print axioms erdos1011_lp_false_of_bounded_conditions_and_system
