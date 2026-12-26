import ProofLab.Erdos1011LPV2S8L7Batch3R159J149T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R159 J149 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R159J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 159 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 159 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R159J149t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R159J149t2_rows []
    [(541, true, 1), (574, true, 1), (575, true, 1)]
    [] (by decide +kernel) x
    hrows hbounds hidx

