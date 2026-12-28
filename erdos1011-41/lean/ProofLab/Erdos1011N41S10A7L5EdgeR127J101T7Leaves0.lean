import ProofLab.Erdos1011N41S10A7L5EdgeR127J101T7Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R127J101t7_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 7 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 7 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R127J101t7_sparse0)
    (cert := [(0, true, 16), (1, true, 16), (2, true, 16), (3, true, 16), (4, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (8, true, 16), (9, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 16), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 10), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 4), (25, true, 6), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 4), (30, true, 6), (31, true, 16), (32, true, 8), (33, true, 16), (34, true, 8), (35, true, 8), (36, true, 16), (37, true, 10), (38, true, 2), (39, true, 2), (40, true, 6), (41, true, 10), (42, true, 10), (43, true, 14), (44, true, 12), (45, true, 5), (46, true, 3), (47, true, 16), (48, true, 16), (49, true, 16)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R127J101t7_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
