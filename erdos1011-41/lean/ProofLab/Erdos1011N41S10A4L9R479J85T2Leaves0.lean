import ProofLab.Erdos1011N41S10A4L9R479J85T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a4l9_R479J85t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 479 85 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 9 4 71 21 0 479 85 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a4l9_R479J85t2_sparse0)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 24), (5, true, 8), (6, true, 16), (7, true, 16), (8, true, 8), (9, true, 16), (10, true, 8), (11, true, 8), (12, true, 40), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 40), (17, true, 16), (18, true, 24), (19, true, 34), (20, true, 16), (21, true, 16), (22, true, 8), (23, true, 40), (24, true, 2), (25, true, 16), (26, true, 40), (27, true, 10), (28, true, 16), (29, true, 16), (30, true, 16), (31, true, 10), (32, true, 40), (33, true, 16), (34, true, 18), (35, true, 16), (36, true, 16), (37, true, 9), (38, true, 16), (39, true, 16), (40, true, 16), (41, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a4l9_R479J85t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
