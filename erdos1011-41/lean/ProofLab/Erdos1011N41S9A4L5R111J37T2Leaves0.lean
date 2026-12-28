import ProofLab.Erdos1011N41S9A4L5R111J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 111 37 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 111 37 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R111J37t2_sparse0)
    (cert := [(0, true, 90), (1, true, 90), (2, true, 90), (3, true, 90), (4, true, 90), (5, true, 90), (6, true, 90), (7, true, 18), (8, true, 90), (9, true, 90), (10, true, 72), (11, true, 72), (12, true, 90), (13, true, 58), (14, true, 58), (15, true, 162), (16, true, 162), (17, true, 58), (18, true, 58), (19, true, 162), (20, true, 108), (21, true, 54), (22, true, 32), (23, true, 6), (24, true, 20), (25, true, 72), (26, true, 90), (27, true, 18), (28, true, 126), (29, true, 180), (30, true, 52), (31, true, 6), (32, true, 26), (33, true, 32), (34, true, 26), (35, true, 32), (36, true, 58), (37, true, 162), (38, true, 18), (39, true, 90), (40, true, 180), (41, true, 18), (42, true, 18), (43, true, 29), (44, true, 52), (45, true, 90), (46, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
