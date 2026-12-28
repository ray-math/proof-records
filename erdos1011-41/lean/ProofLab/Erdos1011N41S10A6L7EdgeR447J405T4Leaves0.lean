import ProofLab.Erdos1011N41S10A6L7EdgeR447J405T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R447J405t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 447 405 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R447J405t4_sparse0)
    (cert := [(0, true, 140), (1, true, 140), (2, true, 140), (3, true, 140), (4, true, 140), (5, true, 140), (6, true, 140), (7, true, 140), (8, true, 140), (9, true, 140), (10, true, 140), (11, true, 140), (12, true, 140), (13, true, 70), (14, true, 140), (15, true, 140), (16, true, 140), (17, true, 110), (18, true, 110), (19, true, 10), (20, true, 110), (21, true, 110), (22, true, 10), (23, true, 110), (24, true, 10), (25, true, 10), (26, true, 10), (27, true, 126), (28, true, 26), (29, true, 168), (30, true, 126), (31, true, 126), (32, true, 68), (33, true, 96), (34, true, 216), (35, true, 100), (36, true, 140), (37, true, 70), (38, true, 140), (39, true, 70), (40, true, 5), (41, true, 100), (42, true, 140), (43, true, 140), (44, true, 140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R447J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
