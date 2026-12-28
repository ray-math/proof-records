import ProofLab.Erdos1011N41S10A5L7R253J133T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R253J133t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 253 133 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 253 133 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R253J133t2_sparse0)
    (cert := [(0, true, 24), (1, true, 13), (2, true, 24), (3, true, 24), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 24), (10, true, 24), (11, true, 24), (12, true, 54), (13, true, 11), (14, true, 4), (15, true, 7), (16, true, 11), (17, true, 6), (18, true, 24), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 6), (25, true, 12), (26, true, 24), (27, true, 24), (28, true, 18), (29, true, 24), (30, true, 6), (31, true, 24), (32, true, 24), (33, true, 11), (34, true, 11), (35, true, 9), (36, true, 2), (37, true, 24), (38, true, 24), (39, true, 24), (40, true, 17), (41, true, 11), (42, true, 28), (43, true, 11), (44, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R253J133t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
