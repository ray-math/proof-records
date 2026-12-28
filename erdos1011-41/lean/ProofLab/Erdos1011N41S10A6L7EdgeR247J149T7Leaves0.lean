import ProofLab.Erdos1011N41S10A6L7EdgeR247J149T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R247J149t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 247 149 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R247J149t7_sparse0)
    (cert := [(0, true, 14), (1, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 14), (8, true, 4), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 10), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 10), (22, true, 7), (23, true, 7), (24, true, 7), (25, true, 7), (26, true, 2), (27, true, 8), (28, true, 7), (29, true, 7), (30, true, 14), (31, true, 7), (32, true, 14), (33, true, 7), (34, true, 6), (35, true, 4), (36, true, 10), (37, true, 10), (38, true, 4), (39, true, 6), (40, true, 8), (41, true, 12), (42, true, 4), (43, true, 3), (44, true, 4), (45, true, 14), (46, true, 10), (47, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R247J149t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
