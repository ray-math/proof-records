import ProofLab.Erdos1011N41S10A7L5EdgeR239J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a7l5edge_R239J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 239 101 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 71 15 1 239 101 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a7l5edge_R239J101t2_sparse0)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 3), (3, true, 3), (4, true, 3), (5, true, 6), (6, true, 6), (7, true, 6), (8, true, 3), (9, true, 6), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 6), (17, true, 6), (18, true, 6), (19, true, 2), (20, true, 10), (21, true, 2), (22, true, 4), (23, true, 6), (24, true, 12), (25, true, 12), (26, true, 4), (27, true, 8), (28, true, 6), (29, true, 6), (30, true, 14), (31, true, 8), (32, true, 2), (33, true, 6), (34, true, 6), (35, true, 6), (36, true, 6), (37, true, 12), (38, true, 14), (39, true, 8), (40, true, 2), (41, true, 8), (42, true, 14), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 6), (47, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a7l5edge_R239J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
