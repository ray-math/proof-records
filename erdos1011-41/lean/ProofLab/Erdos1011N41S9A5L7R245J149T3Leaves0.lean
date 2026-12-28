import ProofLab.Erdos1011N41S9A5L7R245J149T3Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R245J149t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 3 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R245J149t3_sparse0)
    (cert := [(2, true, 4), (3, true, 4), (5, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (11, true, 2), (12, true, 2), (14, true, 4), (15, true, 4), (24, true, 40), (26, true, 8), (29, true, 2), (30, true, 2), (33, true, 2), (35, true, 4), (36, true, 4), (37, true, 2), (38, true, 2), (40, true, 4), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 8), (46, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 8), (53, true, 4), (54, true, 4), (55, true, 4), (57, true, 4), (58, true, 16), (69, true, 1), (72, true, 3), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 4), (103, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R245J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R245J149t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 245 149 3 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R245J149t3_sparse0)
    (cert := [(0, true, 9), (1, true, 11), (2, true, 17), (3, true, 28), (4, true, 24), (5, true, 20), (6, true, 16), (7, true, 24), (8, true, 20), (10, true, 1), (11, true, 18), (12, true, 18), (13, true, 3), (14, true, 8), (16, true, 3), (17, true, 1), (18, true, 1), (19, true, 4), (20, true, 3), (21, true, 1), (22, true, 4), (23, true, 3), (25, true, 20), (27, true, 8), (28, true, 6), (29, true, 12), (30, true, 16), (31, true, 2), (32, true, 1), (34, true, 8), (35, true, 8), (36, true, 22), (37, true, 18), (38, true, 12), (39, true, 6), (40, true, 24), (41, true, 8), (42, true, 6), (45, true, 8), (46, true, 8), (49, true, 8), (51, true, 4), (52, true, 4), (53, true, 11), (56, true, 8), (59, true, 20), (60, true, 8), (61, true, 3), (62, true, 1), (63, true, 1), (64, true, 4), (65, true, 3), (66, true, 1), (67, true, 4), (68, true, 3), (70, true, 8), (71, true, 2), (73, true, 7), (74, true, 28), (75, true, 28), (76, true, 24), (77, true, 20), (78, true, 4), (79, true, 1), (80, true, 3), (81, true, 3), (82, true, 1), (83, true, 1), (84, true, 4), (85, true, 3), (86, true, 1), (87, true, 4), (88, true, 3), (89, true, 1), (90, true, 3), (91, true, 3), (92, true, 1), (93, true, 1), (94, true, 4), (95, true, 3), (96, true, 1), (97, true, 4), (98, true, 3), (99, true, 3), (100, true, 1), (101, true, 4), (102, true, 4), (103, true, 20)])
    (bcert := [(1126, false, 1), (1132, false, 3), (1133, false, 3), (1142, false, 1), (1158, false, 1), (1164, false, 3), (1190, false, 1), (1196, false, 3), (1206, false, 1), (1254, false, 1), (1260, false, 3), (1261, false, 3), (1380, false, 4), (1381, false, 4), (1382, false, 1), (1384, false, 4), (1385, false, 4), (1388, false, 3), (1389, false, 3), (1396, false, 4), (1398, false, 1), (1412, false, 4), (1414, false, 1), (1420, false, 3), (1444, false, 4), (1446, false, 1), (1452, false, 3), (1460, false, 4), (1462, false, 1), (1508, false, 4), (1509, false, 4), (1510, false, 1), (1512, false, 4), (1513, false, 4), (1516, false, 3), (1517, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R245J149t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
