import ProofLab.Erdos1011N41S10A7L5EdgeR255J229T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R255J229t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 255 229 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R255J229t7_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 40), (9, true, 40), (10, true, 40), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 40), (15, true, 40), (16, true, 40), (17, true, 40), (18, true, 20), (19, true, 20), (20, true, 20), (21, true, 15), (22, true, 20), (23, true, 20), (24, true, 20), (25, true, 15), (26, true, 24), (27, true, 24), (28, true, 12), (29, true, 24), (30, true, 24), (31, true, 12), (32, true, 4), (33, true, 44), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 40), (38, true, 15), (39, true, 15), (40, true, 10), (41, true, 5), (42, true, 15), (43, true, 15), (44, true, 25), (45, true, 5), (46, true, 25), (47, true, 15), (48, true, 5), (49, true, 40), (50, true, 40), (51, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R255J229t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
