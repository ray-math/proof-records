import ProofLab.Erdos1011N41S10A4L7R127J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R127J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 127 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 127 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R127J21t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 6), (3, true, 4), (4, true, 60), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 8), (11, true, 8), (12, true, 10), (13, true, 120), (14, true, 6), (15, true, 10), (16, true, 8), (17, true, 10), (18, true, 50), (19, true, 30), (20, true, 110), (21, true, 440), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 90), (36, true, 90), (37, true, 90), (38, true, 180), (39, true, 2), (40, true, 156), (41, true, 146), (42, true, 148), (43, true, 2), (44, true, 150), (45, true, 150), (46, true, 150), (47, true, 10), (48, true, 10), (49, true, 10), (50, true, 200), (51, true, 20), (52, true, 200), (53, true, 1), (54, true, 224), (55, true, 10), (56, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R127J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
