import ProofLab.Erdos1011N41S10A4L5R127J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J97t2_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 40), (8, true, 110), (9, true, 24), (10, true, 8), (11, true, 16), (12, true, 24), (13, true, 8), (14, true, 16), (15, true, 24), (16, true, 24), (17, true, 16), (18, true, 8), (19, true, 24), (20, true, 16), (21, true, 8), (22, true, 24), (23, true, 24), (24, true, 8), (25, true, 16), (26, true, 8), (27, true, 16), (28, true, 40), (29, true, 40), (30, true, 40), (31, true, 30), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 30), (36, true, 40), (37, true, 40), (38, true, 40), (39, true, 10), (40, true, 10), (41, true, 10), (42, true, 40), (43, true, 40), (44, true, 40), (45, true, 30), (46, true, 24), (47, true, 24), (48, true, 24), (49, true, 51), (50, true, 40), (51, true, 40), (52, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
