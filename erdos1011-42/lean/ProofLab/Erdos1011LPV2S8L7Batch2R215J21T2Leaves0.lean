import ProofLab.Erdos1011LPV2S8L7Batch2R215J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s8l7 R215 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l7_R215J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 215 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 7 4 40 13 0 215 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s8l7_R215J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s8l7_R215J21t2_rows []
    [(0, true, 8), (24, true, 4), (36, true, 6), (52, true, 6), (56, true, 6), (66, true, 4), (76, true, 6), (82, true, 4), (87, true, 2), (88, true, 4), (92, true, 4), (93, true, 2), (96, true, 4), (97, true, 4), (98, true, 6), (105, true, 4), (113, true, 2), (132, true, 4), (145, true, 2), (153, true, 2), (158, true, 2), (163, true, 4), (184, true, 2), (185, true, 4), (186, true, 4), (197, true, 8), (210, true, 4), (224, true, 2), (227, true, 2), (236, true, 2), (238, true, 2), (308, true, 4), (328, true, 1), (474, true, 4), (476, true, 2), (488, true, 2)]
    [(268, false, 4)] (by decide +kernel) x
    hrows hbounds hidx

