import ProofLab.Erdos1011PricingLPSemanticBounded
import ProofLab.Erdos1011S8EqSemanticBaseCodes
import ProofLab.Erdos1011S8EqSemanticAux

theorem erdos1011_s8eqValuation_satisfies_rows_BaseBounded
    {ell alpha allow emax R J t W smax : Nat}
    (hell5 : 5 ≤ ell) (hell8 : ell ≤ 8)
    {E : Nat → Nat → Bool} {F : List Nat} {A B P : Finset Nat}
    (htri : ∀ a b c : Nat, a < b → b < c → c < 8 →
      (([(a, b), (a, c), (b, c)].filter (fun e =>
          !erdos1011IsCyclePair ell e.1 e.2)).countP
            (fun e => E e.1 e.2) : Int) ≤
        2 - ([(a, b), (a, c), (b, c)].countP
          (fun e => erdos1011IsCyclePair ell e.1 e.2) : Int))
    (halpha : ∀ S : Nat, S < 2 ^ 8 → erdos1011Weight16 S = alpha + 1 →
      (∀ i : Nat, i < ell →
        ¬ (S.testBit i ∧
          S.testBit (if i + 1 < ell then i + 1 else 0))) →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
          S.testBit e.1 && S.testBit e.2)).countP
            (fun e => E e.1 e.2) : Int))
    (hedge : ((erdos1011CandPairs 8 ell).countP
        (fun e => E e.1 e.2) : Int) ≤ (emax : Int) - ell)
    (hprice : ∀ a : Nat, a < 11 → ∀ b : Nat, b < 21 →
      2 * (allow : Int) + 2 * t ≤
        (erdos1011Weight16 J *
          (b + a * erdos1011Weight16
            (erdos1011Outside R J)) : Int) +
        ((erdos1011CapUniverse 8 ell alpha).map (fun I =>
          (erdos1011Residue R J a b I : Int) *
            (1 - erdos1011LPKilled 8 ell E I))).sum +
        2 * (ell + ((erdos1011CandPairs 8 ell).countP
          (fun e => E e.1 e.2) : Int)))
    (hj : ∀ e ∈ erdos1011CandPairs 8 ell,
      J.testBit e.1 → J.testBit e.2 → E e.1 e.2 = false)
    (hclose : E 0 (ell - 1) = false)
    (hrainbow : ∀ col ∈ erdos1011ColouringLists 8,
      ((List.range ell).all (fun i =>
        col[i]! != col[if i + 1 < ell then i + 1 else 0]!) = true) →
      (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
          [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
        (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
        = true) →
      ((erdos1011CapUniverse 8 ell alpha).filter
          (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] →
      1 ≤ (((erdos1011CandPairs 8 ell).filter (fun e =>
            col[e.1]! == col[e.2]!)).countP
              (fun e => E e.1 e.2) : Int) +
        (((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => erdos1011IsRainbowMask 8 I col)).map
          (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum)
    (hcover : 2 ≤ t →
      (((erdos1011CoverCandidates 8 ell alpha R).countP
          (fun I => I ∈ F) : Int) ≤ (t : Int) - 1) ∧
      (∀ I ∈ erdos1011CoverCandidates 8 ell alpha R,
        I ∈ F → erdos1011LPKilled 8 ell E I = 0) ∧
      (∀ v : Nat, v < 8 → ¬ R.testBit v →
        ∃ I ∈ erdos1011CoverCandidates 8 ell alpha R,
          I ∈ F ∧ I.testBit v) ∧
      (∀ col ∈ erdos1011ColouringLists 8,
        ((List.range ell).all (fun i =>
          col[i]! != col[if i + 1 < ell then i + 1 else 0]!)
          = true) →
        (([[0, 1, 2], [0, 2, 1], [1, 0, 2],
            [1, 2, 0], [2, 0, 1], [2, 1, 0]] : List (List Nat)).all
          (fun perm => decide (col ≤ col.map (fun c => perm[c]!)))
          = true) →
        ((erdos1011CapUniverse 8 ell alpha).filter
            (fun I => erdos1011IsRainbowMask 8 I col)) ≠ [] →
        1 ≤ ((((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).filter
            (fun I => I &&& ((2 ^ 8 - 1) ^^^ R) ≠ 0)).countP
              (fun I => I ∈ F) : Int) +
          (((erdos1011CandPairs 8 ell).filter (fun e =>
              col[e.1]! == col[e.2]!)).countP
                (fun e => E e.1 e.2) : Int) +
          ((((erdos1011CapUniverse 8 ell alpha).filter
              (fun I => erdos1011IsRainbowMask 8 I col)).filter
            (fun I => I &&& ((2 ^ 8 - 1) ^^^ R) = 0)).map
            (fun I => 1 - erdos1011LPKilled 8 ell E I)).sum))
    (hW : erdos1011Weight P ≤ W) :
    ∀ r ∈ erdos1011LPRows 8 ell alpha allow emax 0 R J t,
      r.Satisfies (erdos1011S8EqValuation ell E F A B P) ∧
        ∀ p ∈ r.coeffs, p.1 < 4096 := by
  intro r hr
  have hbase := erdos1011_lpValuation_satisfies_rows_bounded
    (s := 8) (ell := ell) (alpha := alpha) (allow := allow)
    (emax := emax) (ext := 0) (R := R) (J := J) (t := t)
    (E := E) (F := F) (by omega) hell5 hell8 htri halpha hedge
    (fun h => by omega) (fun h => by omega) hprice hj hclose
    hrainbow hcover r hr
  refine ⟨?_, hbase.2⟩
  rw [erdos1011_row_satisfies_congr
    (x := erdos1011S8EqValuation ell E F A B P)
    (y := erdos1011LPValuation 8 ell E F)
    (fun p hp => erdos1011_s8eqValuation_lp
      (erdos1011_lpRows8_codes_lt hell8 r hr p hp))]
  exact hbase.1

#print axioms erdos1011_s8eqValuation_satisfies_rows_BaseBounded
