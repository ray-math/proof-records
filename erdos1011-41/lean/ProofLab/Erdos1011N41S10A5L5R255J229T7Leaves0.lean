import ProofLab.Erdos1011N41S10A5L5R255J229T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t7_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 5), (3, true, 5), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 5), (10, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 5), (22, true, 5), (23, true, 5), (24, true, 5), (25, true, 5), (26, true, 6), (27, true, 6), (28, true, 3), (29, true, 6), (30, true, 6), (31, true, 3), (32, true, 1), (33, true, 11), (34, true, 5), (35, true, 5), (36, true, 5), (37, true, 10), (38, true, 5), (39, true, 5), (40, true, 5), (41, true, 5), (42, true, 5), (43, true, 5), (44, true, 5), (45, true, 5), (46, true, 5), (47, true, 5), (48, true, 5), (49, true, 10), (50, true, 10), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 10), (55, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
