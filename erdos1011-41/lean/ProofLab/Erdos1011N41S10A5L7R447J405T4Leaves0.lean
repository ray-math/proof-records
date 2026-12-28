import ProofLab.Erdos1011N41S10A5L7R447J405T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R447J405t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 4 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 447 405 4 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R447J405t4_sparse0)
    (cert := [(0, true, 27), (1, true, 53), (2, true, 53), (3, true, 89), (4, true, 89), (5, true, 107), (6, true, 72), (7, true, 134), (8, true, 98), (9, true, 125), (10, true, 80), (11, true, 53), (12, true, 125), (13, true, 58), (14, true, 98), (15, true, 116), (16, true, 9), (17, true, 9), (18, true, 67), (19, true, 67), (20, true, 9), (21, true, 9), (22, true, 9), (23, true, 9), (24, true, 9), (25, true, 9), (26, true, 9), (27, true, 9), (28, true, 63), (29, true, 9), (30, true, 9), (31, true, 9), (32, true, 9), (33, true, 27), (34, true, 27), (35, true, 9), (36, true, 67), (37, true, 67), (38, true, 67), (39, true, 9), (40, true, 9), (41, true, 9), (42, true, 9), (43, true, 67), (44, true, 67), (45, true, 67), (46, true, 67), (47, true, 67), (48, true, 67), (49, true, 134), (50, true, 62), (51, true, 1), (52, true, 9), (53, true, 9), (54, true, 9), (55, true, 9), (56, true, 9), (57, true, 9), (58, true, 9), (59, true, 9), (60, true, 4), (61, true, 59), (62, true, 63), (63, true, 9), (64, true, 9), (65, true, 9), (66, true, 9), (67, true, 9), (68, true, 9), (69, true, 9), (70, true, 9), (71, true, 1), (72, true, 62), (73, true, 63), (74, true, 63), (75, true, 61), (76, true, 2), (77, true, 9), (78, true, 9), (79, true, 9), (80, true, 9), (81, true, 9), (82, true, 63), (83, true, 63), (84, true, 63), (85, true, 4), (86, true, 18), (87, true, 45), (88, true, 45), (89, true, 134), (90, true, 134), (91, true, 54), (92, true, 81), (93, true, 134), (94, true, 125), (95, true, 9)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R447J405t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
