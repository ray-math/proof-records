import ProofLab.Erdos1011N41S10A4L5R127J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l5_R127J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 4 71 21 0 127 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l5_R127J37t2_sparse0)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 200), (3, true, 10), (4, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 40), (9, true, 190), (10, true, 30), (11, true, 30), (12, true, 40), (13, true, 680), (14, true, 2), (15, true, 4), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 2), (26, true, 4), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 2), (32, true, 4), (33, true, 230), (34, true, 230), (35, true, 230), (36, true, 2), (37, true, 4), (38, true, 230), (39, true, 230), (40, true, 230), (41, true, 50), (42, true, 50), (43, true, 50), (44, true, 300), (45, true, 240), (46, true, 6), (47, true, 110), (48, true, 110), (49, true, 110), (50, true, 60), (51, true, 300), (52, true, 6), (53, true, 339), (54, true, 10), (55, true, 10), (56, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l5_R127J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
