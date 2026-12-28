import ProofLab.Erdos1011N41S10A4L7R247J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J21t2_sparse0)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (3, true, 72), (4, true, 24), (5, true, 24), (6, true, 24), (7, true, 24), (8, true, 24), (9, true, 72), (10, true, 24), (11, true, 24), (12, true, 24), (13, true, 24), (14, true, 24), (15, true, 126), (16, true, 24), (17, true, 4), (18, true, 8), (19, true, 20), (20, true, 24), (21, true, 4), (22, true, 24), (23, true, 4), (24, true, 48), (25, true, 72), (26, true, 30), (27, true, 8), (28, true, 20), (29, true, 4), (30, true, 24), (31, true, 48), (32, true, 72), (33, true, 30), (34, true, 24), (35, true, 72), (36, true, 24), (37, true, 24), (38, true, 6), (39, true, 48), (40, true, 18), (41, true, 24), (42, true, 48), (43, true, 12), (44, true, 28), (45, true, 47), (46, true, 24), (47, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
