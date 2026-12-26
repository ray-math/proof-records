import ProofLab.Erdos1011LPV2S9A4L7Probe1R119J21T2RowsEq
import ProofLab.Erdos1011PricingLPLeaf

/- s9a4l7 R119 J21 t2: reflected Farkas checks, part 0. -/

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a4l7_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 119 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 57 17 0 119 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  rw [← erdos1011LP_s9a4l7_R119J21t2_rows_eq] at hrows hidx
  exact erdos1011_lp_leaf_infeasible_rows erdos1011LP_s9a4l7_R119J21t2_rows []
    [(0, true, 6), (3, true, 6), (28, true, 6), (29, true, 6), (31, true, 6), (50, true, 6), (74, true, 6), (91, true, 14), (193, true, 6), (196, true, 1), (315, true, 6), (316, true, 1), (412, true, 5), (413, true, 2), (421, true, 6), (423, true, 1), (429, true, 6), (430, true, 6), (431, true, 6), (432, true, 2), (442, true, 5), (443, true, 2), (454, true, 4), (457, true, 3), (487, true, 4), (488, true, 6), (489, true, 6), (490, true, 4), (510, true, 6), (513, true, 6), (514, true, 6), (515, true, 2), (656, true, 7), (657, true, 3), (755, true, 6), (757, true, 6)]
    [] (by decide +kernel) x
    hrows hbounds hidx

