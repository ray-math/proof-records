import ProofLab.Erdos1011N41S10A6L7EdgeR1023J917T1Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R1023J917t1_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 1023 917 1 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 1023 917 1 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R1023J917t1_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (3, true, 6), (4, true, 10), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 2), (16, true, 2), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 2), (22, true, 4), (23, true, 6), (24, true, 8), (25, true, 8), (26, true, 2), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 2), (31, true, 2), (32, true, 8), (33, true, 8), (34, true, 9), (35, true, 8), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 6), (40, true, 8), (41, true, 8), (42, true, 8), (43, true, 8), (44, true, 8)])
    (bcert := [(102, false, 18), (108, false, 18), (110, false, 28), (132, false, 18), (134, false, 28), (140, false, 36), (142, false, 46), (164, false, 18), (166, false, 28), (172, false, 28), (174, false, 54)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R1023J917t1_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
