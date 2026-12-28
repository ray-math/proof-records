import ProofLab.Erdos1011N41S10A5L5R239J97T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R239J97t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 97 3 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 239 97 3 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R239J97t3_sparse0)
    (cert := [(0, true, 44), (1, true, 44), (2, true, 44), (3, true, 44), (4, true, 44), (5, true, 44), (6, true, 44), (7, true, 44), (8, true, 34), (9, true, 44), (10, true, 44), (11, true, 44), (12, true, 66), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (18, true, 10), (19, true, 10), (20, true, 10), (21, true, 10), (22, true, 44), (23, true, 24), (24, true, 44), (25, true, 8), (26, true, 44), (27, true, 34), (28, true, 6), (29, true, 36), (30, true, 44), (31, true, 22), (32, true, 44), (33, true, 22), (34, true, 44), (35, true, 44), (36, true, 10), (37, true, 44), (38, true, 8), (39, true, 34), (40, true, 34), (41, true, 10), (42, true, 45), (43, true, 44), (44, true, 44), (45, true, 44)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R239J97t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
