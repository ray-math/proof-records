import ProofLab.Erdos1011N41S9A4L5R127J97T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J97t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 97 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 97 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J97t2_sparse0)
    (cert := [(0, true, 40), (1, true, 40), (2, true, 40), (3, true, 40), (4, true, 40), (5, true, 40), (6, true, 40), (7, true, 50), (8, true, 16), (9, true, 32), (10, true, 8), (11, true, 40), (12, true, 40), (13, true, 40), (14, true, 10), (15, true, 40), (16, true, 40), (17, true, 10), (18, true, 40), (19, true, 40), (20, true, 10), (21, true, 40), (22, true, 40), (23, true, 10), (24, true, 16), (25, true, 32), (26, true, 8), (27, true, 40), (28, true, 8), (29, true, 40), (30, true, 3), (31, true, 42), (32, true, 40), (33, true, 40), (34, true, 40), (35, true, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J97t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
