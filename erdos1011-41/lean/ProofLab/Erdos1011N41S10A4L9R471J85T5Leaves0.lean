import ProofLab.Erdos1011N41S10A4L9R471J85T5Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R471J85t5_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 5 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 471 85 5 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R471J85t5_sparse0)
    (cert := [(0, true, 30), (1, true, 90), (2, true, 30), (3, true, 30), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 90), (8, true, 30), (9, true, 30), (10, true, 30), (11, true, 90), (12, true, 30), (13, true, 60), (14, true, 8), (15, true, 38), (16, true, 30), (17, true, 38), (18, true, 16), (19, true, 22), (20, true, 26), (21, true, 12), (22, true, 30), (23, true, 22), (24, true, 16), (25, true, 30), (26, true, 30), (27, true, 48), (28, true, 28), (29, true, 30), (30, true, 30), (31, true, 30), (32, true, 30), (33, true, 38), (34, true, 38), (35, true, 22), (36, true, 40), (37, true, 14), (38, true, 38), (39, true, 8), (40, true, 30), (41, true, 14), (42, true, 62), (43, true, 11), (44, true, 8), (45, true, 30), (46, true, 30), (47, true, 30), (48, true, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R471J85t5_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
