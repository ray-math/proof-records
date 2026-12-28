import ProofLab.Erdos1011N41S10A6L7EdgeR511J405T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R511J405t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 511 405 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R511J405t5_sparse0)
    (cert := [(0, true, 20), (1, true, 70), (2, true, 70), (3, true, 50), (4, true, 50), (5, true, 70), (6, true, 70), (7, true, 70), (8, true, 70), (9, true, 70), (10, true, 70), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 20), (16, true, 70), (17, true, 70), (18, true, 70), (19, true, 70), (20, true, 56), (21, true, 14), (22, true, 70), (23, true, 28), (24, true, 42), (25, true, 28), (26, true, 28), (27, true, 70), (28, true, 56), (29, true, 14), (30, true, 70), (31, true, 28), (32, true, 14), (33, true, 28), (34, true, 20), (35, true, 20), (36, true, 20), (37, true, 20), (38, true, 20), (39, true, 10), (40, true, 10), (41, true, 70), (42, true, 20), (43, true, 20), (44, true, 20), (45, true, 15), (46, true, 70), (47, true, 70), (48, true, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R511J405t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
