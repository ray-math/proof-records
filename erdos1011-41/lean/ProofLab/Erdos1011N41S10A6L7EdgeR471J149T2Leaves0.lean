import ProofLab.Erdos1011N41S10A6L7EdgeR471J149T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R471J149t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 149 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 471 149 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R471J149t2_sparse0)
    (cert := [(0, true, 9), (1, true, 9), (2, true, 9), (3, true, 9), (4, true, 9), (5, true, 9), (6, true, 15), (7, true, 9), (8, true, 9), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 5), (14, true, 29), (15, true, 5), (16, true, 9), (17, true, 9), (18, true, 6), (19, true, 9), (20, true, 6), (21, true, 9), (22, true, 9), (23, true, 6), (24, true, 9), (25, true, 9), (26, true, 9), (27, true, 3), (28, true, 3), (29, true, 9), (30, true, 1), (31, true, 23), (32, true, 24), (33, true, 19), (34, true, 29), (35, true, 20), (36, true, 5), (37, true, 29), (38, true, 4), (39, true, 5), (40, true, 1), (41, true, 12), (42, true, 9), (43, true, 9), (44, true, 9), (45, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R471J149t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
