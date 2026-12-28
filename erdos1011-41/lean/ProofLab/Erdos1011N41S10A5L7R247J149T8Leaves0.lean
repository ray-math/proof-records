import ProofLab.Erdos1011N41S10A5L7R247J149T8Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t8_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 8 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 8 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t8_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 3), (6, true, 2), (7, true, 3), (8, true, 3), (9, true, 3), (10, true, 1), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 1), (15, true, 3), (16, true, 2), (17, true, 2), (18, true, 1), (19, true, 1), (20, true, 3), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 2), (26, true, 3), (27, true, 3), (28, true, 1), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 3), (33, true, 2), (34, true, 2), (35, true, 1), (36, true, 2), (37, true, 3), (38, true, 1), (39, true, 3), (40, true, 3), (41, true, 1), (42, true, 1), (43, true, 3), (44, true, 3), (45, true, 1), (46, true, 2), (47, true, 1), (48, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R247J149t8_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
