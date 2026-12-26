import ProofLab.Erdos1011LPV2S8L7Batch3R245J149T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R245 J149 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R245J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 245 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 245 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R245J149t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R245J149t2_rows []
    [(0, true, 8), (21, true, 6), (36, true, 4), (46, true, 2), (52, true, 4), (56, true, 2), (82, true, 2), (90, true, 2), (96, true, 2), (97, true, 2), (101, true, 2), (105, true, 2), (108, true, 2), (109, true, 2), (161, true, 2), (288, true, 1), (472, true, 4), (473, true, 8), (475, true, 8), (476, true, 2), (541, true, 4), (573, true, 4), (582, true, 4)]
    [(1126, false, 4), (1132, false, 4), (1133, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1164, false, 4), (1166, false, 4), (1190, false, 4), (1196, false, 4), (1198, false, 4), (1206, false, 4), (1254, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

