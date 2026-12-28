import ProofLab.Erdos1011N41S10A4L7R247J149T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l7_R247J149t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 4 71 21 0 247 149 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l7_R247J149t4_sparse0)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 270), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 40), (8, true, 270), (9, true, 90), (10, true, 90), (11, true, 180), (12, true, 54), (13, true, 50), (14, true, 144), (15, true, 50), (16, true, 18), (17, true, 126), (18, true, 90), (19, true, 54), (20, true, 50), (21, true, 10), (22, true, 40), (23, true, 10), (24, true, 40), (25, true, 50), (26, true, 144), (27, true, 30), (28, true, 20), (29, true, 126), (30, true, 18), (31, true, 144), (32, true, 10), (33, true, 40), (34, true, 50), (35, true, 50), (36, true, 20), (37, true, 30), (38, true, 144), (39, true, 50), (40, true, 30), (41, true, 20), (42, true, 126), (43, true, 126), (44, true, 36), (45, true, 50), (46, true, 50), (47, true, 144), (48, true, 252), (49, true, 36), (50, true, 90), (51, true, 54), (52, true, 252), (53, true, 36), (54, true, 20), (55, true, 30), (56, true, 40), (57, true, 10), (58, true, 50), (59, true, 30), (60, true, 20), (61, true, 25), (62, true, 47), (63, true, 90), (64, true, 90), (65, true, 90), (66, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l7_R247J149t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
