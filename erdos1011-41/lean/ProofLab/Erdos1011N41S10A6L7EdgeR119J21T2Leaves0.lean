import ProofLab.Erdos1011N41S10A6L7EdgeR119J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l7edge_R119J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 119 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 6 71 19 1 119 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l7edge_R119J21t2_sparse0)
    (cert := [(0, true, 2234), (1, true, 216), (2, true, 2234), (3, true, 1156), (4, true, 1940), (5, true, 862), (6, true, 2234), (7, true, 196), (8, true, 2234), (9, true, 2136), (10, true, 7218), (11, true, 2234), (12, true, 2234), (13, true, 2234), (14, true, 98), (15, true, 98), (16, true, 98), (17, true, 98), (18, true, 98), (19, true, 98), (20, true, 98), (21, true, 98), (22, true, 98), (23, true, 98), (24, true, 98), (25, true, 98), (26, true, 98), (27, true, 98), (28, true, 98), (29, true, 98), (30, true, 98), (31, true, 1410), (32, true, 98), (33, true, 98), (34, true, 98), (35, true, 98), (36, true, 98), (37, true, 98), (38, true, 98), (39, true, 98), (40, true, 98), (41, true, 98), (42, true, 40), (43, true, 58), (44, true, 98), (45, true, 98), (46, true, 98), (47, true, 1410), (48, true, 98), (49, true, 98), (50, true, 98), (51, true, 98), (52, true, 98), (53, true, 98), (54, true, 98), (55, true, 1410), (56, true, 98), (57, true, 98), (58, true, 98), (59, true, 98), (60, true, 98), (61, true, 1410), (62, true, 1508), (63, true, 2136), (64, true, 2136), (65, true, 2136), (66, true, 2136), (67, true, 810), (68, true, 726), (69, true, 684), (70, true, 98), (71, true, 726), (72, true, 684), (73, true, 2136), (74, true, 726), (75, true, 2136), (76, true, 2136), (77, true, 726), (78, true, 2136), (79, true, 768), (80, true, 98), (81, true, 98), (82, true, 98), (83, true, 2136), (84, true, 810), (85, true, 2136), (86, true, 2136), (87, true, 2136), (88, true, 98), (89, true, 2136), (90, true, 516), (91, true, 2234), (92, true, 2234), (93, true, 2234), (94, true, 98), (95, true, 705), (96, true, 3972), (97, true, 2234), (98, true, 2136), (99, true, 98)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l7edge_R119J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
