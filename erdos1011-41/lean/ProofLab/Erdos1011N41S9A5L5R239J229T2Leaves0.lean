import ProofLab.Erdos1011N41S9A5L5R239J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 229 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 229 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J229t2_sparse0)
    (cert := [(0, true, 136), (1, true, 66), (2, true, 56), (3, true, 96), (4, true, 86), (5, true, 126), (6, true, 96), (7, true, 116), (8, true, 96), (9, true, 126), (10, true, 10), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 70), (17, true, 10), (18, true, 30), (19, true, 10), (20, true, 30), (21, true, 126), (22, true, 126), (23, true, 10), (24, true, 126), (25, true, 48), (26, true, 58), (27, true, 58), (28, true, 184), (29, true, 10), (30, true, 10), (31, true, 10), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 28), (36, true, 42), (37, true, 10), (38, true, 10), (39, true, 10), (40, true, 70), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 70), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 70), (49, true, 42), (50, true, 28), (51, true, 10), (52, true, 10), (53, true, 10), (54, true, 70), (55, true, 14), (56, true, 56), (57, true, 70), (58, true, 10), (59, true, 14), (60, true, 56), (61, true, 7), (62, true, 56), (63, true, 136), (64, true, 136), (65, true, 136), (66, true, 40), (67, true, 50), (68, true, 136), (69, true, 136), (70, true, 136), (71, true, 70), (72, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
