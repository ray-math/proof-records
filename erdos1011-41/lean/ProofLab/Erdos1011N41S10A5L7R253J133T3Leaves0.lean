import ProofLab.Erdos1011N41S10A5L7R253J133T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R253J133t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 253 133 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 253 133 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R253J133t3_sparse0)
    (cert := [(0, true, 8), (1, true, 5), (2, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 22), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 8), (15, true, 6), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 2), (20, true, 8), (21, true, 8), (22, true, 4), (23, true, 8), (24, true, 2), (25, true, 8), (26, true, 8), (27, true, 4), (28, true, 8), (29, true, 6), (30, true, 8), (31, true, 8), (32, true, 3), (33, true, 3), (34, true, 1), (35, true, 2), (36, true, 8), (37, true, 8), (38, true, 8), (39, true, 1), (40, true, 8), (41, true, 3), (42, true, 12), (43, true, 3), (44, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R253J133t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
