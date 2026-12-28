import ProofLab.Erdos1011N41S9A5L5R509J229T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R509J229t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 509 229 2 ++ [⟨[(276, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R509J229t2_sparse5)
    (cert := [(0, true, 1554), (1, true, 1134), (2, true, 1134), (3, true, 280), (4, true, 1296), (5, true, 1392), (6, true, 258), (7, true, 162), (8, true, 258), (9, true, 162), (10, true, 258), (11, true, 162), (12, true, 258), (13, true, 162), (14, true, 258), (15, true, 1134), (16, true, 1134), (17, true, 162), (18, true, 258), (19, true, 30), (20, true, 132), (21, true, 1414), (22, true, 138), (23, true, 120), (24, true, 162), (25, true, 1134), (26, true, 1414), (27, true, 258), (28, true, 118), (29, true, 1296), (30, true, 22), (31, true, 1392), (32, true, 162), (33, true, 258), (34, true, 258), (35, true, 258), (36, true, 162), (37, true, 162), (38, true, 162), (39, true, 258), (40, true, 258), (41, true, 258), (42, true, 162), (43, true, 162), (44, true, 162), (45, true, 258), (46, true, 102), (47, true, 156), (48, true, 132), (49, true, 126), (50, true, 162), (51, true, 162), (52, true, 162), (53, true, 258), (54, true, 258), (55, true, 258), (56, true, 162), (57, true, 162), (58, true, 162), (59, true, 60), (60, true, 198), (61, true, 204), (62, true, 54), (63, true, 258), (64, true, 162), (65, true, 162), (66, true, 162), (67, true, 258), (68, true, 258), (69, true, 228), (70, true, 30), (71, true, 162), (72, true, 162), (73, true, 162), (74, true, 126), (75, true, 132), (76, true, 162), (77, true, 707), (78, true, 1554), (79, true, 1554), (80, true, 1554), (81, true, 1554), (82, true, 1554), (83, true, 1554), (84, true, 1554), (85, true, 1554), (86, true, 140), (87, true, 1134), (88, true, 162), (89, true, 258), (90, true, 2268), (91, true, 1134)])
    (bcert := [(110, false, 118), (118, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R509J229t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
