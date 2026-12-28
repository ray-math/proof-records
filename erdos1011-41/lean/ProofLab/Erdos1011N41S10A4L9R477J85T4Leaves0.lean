import ProofLab.Erdos1011N41S10A4L9R477J85T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R477J85t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 477 85 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R477J85t4_sparse0)
    (cert := [(0, true, 30), (1, true, 30), (2, true, 90), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 30), (8, true, 90), (9, true, 30), (10, true, 30), (11, true, 30), (12, true, 90), (13, true, 30), (14, true, 60), (15, true, 8), (16, true, 38), (17, true, 30), (18, true, 38), (19, true, 18), (20, true, 20), (21, true, 38), (22, true, 30), (23, true, 30), (24, true, 38), (25, true, 52), (26, true, 24), (27, true, 30), (28, true, 30), (29, true, 30), (30, true, 30), (31, true, 22), (32, true, 16), (33, true, 20), (34, true, 18), (35, true, 4), (36, true, 72), (37, true, 38), (38, true, 8), (39, true, 30), (40, true, 10), (41, true, 36), (42, true, 30), (43, true, 11), (44, true, 8), (45, true, 30), (46, true, 30), (47, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R477J85t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
