import ProofLab.Erdos1011N41S10A5L5R509J229T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t7_sparse0)
    (cert := [(0, true, 5), (1, true, 5), (2, true, 5), (3, true, 5), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 10), (9, true, 5), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 5), (14, true, 5), (15, true, 5), (16, true, 5), (17, true, 5), (18, true, 5), (19, true, 5), (20, true, 5), (21, true, 6), (22, true, 3), (23, true, 6), (24, true, 5), (25, true, 5), (26, true, 5), (27, true, 5), (28, true, 10), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 5), (33, true, 5), (34, true, 10), (35, true, 5), (36, true, 6), (37, true, 3), (38, true, 6), (39, true, 1), (40, true, 11), (41, true, 10), (42, true, 5), (43, true, 10), (44, true, 5), (45, true, 10), (46, true, 5), (47, true, 10), (48, true, 5)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
