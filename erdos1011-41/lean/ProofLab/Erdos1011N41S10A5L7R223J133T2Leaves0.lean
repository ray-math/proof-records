import ProofLab.Erdos1011N41S10A5L7R223J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R223J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 223 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 223 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R223J133t2_sparse0)
    (cert := [(0, true, 12), (1, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 4), (9, true, 20), (10, true, 24), (11, true, 6), (12, true, 12), (13, true, 24), (14, true, 24), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 24), (19, true, 8), (20, true, 16), (21, true, 12), (22, true, 12), (23, true, 8), (24, true, 28), (25, true, 12), (26, true, 6), (27, true, 12), (28, true, 20), (29, true, 28), (30, true, 16), (31, true, 28), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 12), (36, true, 12), (37, true, 6), (38, true, 12), (39, true, 6), (40, true, 12), (41, true, 12), (42, true, 6), (43, true, 9), (44, true, 3), (45, true, 12), (46, true, 12), (47, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R223J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
