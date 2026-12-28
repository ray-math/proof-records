import ProofLab.Erdos1011N41S9A5L7R247J149T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse6)
    (cert := [(0, true, 1696), (2, true, 1284), (3, true, 114), (5, true, 1168), (6, true, 1284), (7, true, 1696), (8, true, 366), (9, true, 654), (10, true, 242), (11, true, 654), (12, true, 258), (13, true, 654), (14, true, 228), (15, true, 30), (16, true, 242), (17, true, 38), (18, true, 366), (21, true, 646), (22, true, 404), (24, true, 442), (25, true, 166), (26, true, 38), (27, true, 38), (28, true, 456), (29, true, 152), (30, true, 926), (31, true, 1330), (32, true, 76), (33, true, 532), (34, true, 1050), (35, true, 654), (36, true, 1050), (38, true, 918), (39, true, 786), (40, true, 684), (42, true, 654), (44, true, 258), (45, true, 786), (46, true, 918), (48, true, 1308), (51, true, 4534), (53, true, 258), (56, true, 2070), (58, true, 1674), (61, true, 608), (62, true, 38), (66, true, 1050), (69, true, 646), (73, true, 608), (76, true, 608), (77, true, 129), (79, true, 396), (80, true, 926), (81, true, 1292), (82, true, 1534), (83, true, 1572), (84, true, 684), (85, true, 1254), (86, true, 38), (87, true, 38), (90, true, 366), (91, true, 366), (93, true, 646), (96, true, 646), (98, true, 608), (99, true, 608), (100, true, 646), (101, true, 608), (102, true, 242), (104, true, 366), (106, true, 404), (108, true, 242), (109, true, 1050), (110, true, 1050), (112, true, 684), (113, true, 2256), (114, false, 5188)])
    (bcert := [(1132, false, 608), (1133, false, 608), (1134, false, 608), (1164, false, 608), (1165, false, 608), (1166, false, 608), (1196, false, 608), (1198, false, 608), (1260, false, 608), (1262, false, 608), (1292, false, 608), (1294, false, 608), (1380, false, 646), (1381, false, 646), (1382, false, 646), (1384, false, 646), (1385, false, 404), (1396, false, 646), (1398, false, 280), (1400, false, 242), (1412, false, 646), (1413, false, 646), (1414, false, 646), (1416, false, 646), (1417, false, 404), (1444, false, 646), (1446, false, 280), (1460, false, 404), (1462, false, 38), (1508, false, 646), (1510, false, 646), (1512, false, 242), (1524, false, 646), (1526, false, 280), (1528, false, 242), (1540, false, 646), (1542, false, 646), (1544, false, 242), (1572, false, 404), (1574, false, 38), (1588, false, 404), (1590, false, 38)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R247J149t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 247 149 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(420, (1 : Int))], none, some (0 : Int)⟩, ⟨[(390, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R247J149t2_sparse6)
    (cert := [(0, true, 553), (1, true, 416), (2, true, 345), (3, true, 416), (4, true, 345), (5, true, 487), (6, true, 345), (7, true, 482), (9, true, 208), (11, true, 208), (13, true, 208), (16, true, 71), (19, true, 58), (20, true, 2), (21, true, 8), (23, true, 8), (26, true, 8), (29, true, 129), (30, true, 416), (31, true, 424), (33, true, 129), (34, true, 416), (35, true, 208), (36, true, 414), (37, true, 137), (38, true, 624), (40, true, 482), (41, true, 2), (42, true, 208), (43, true, 624), (46, true, 624), (47, true, 137), (49, true, 208), (50, true, 208), (52, true, 553), (54, true, 208), (55, true, 416), (57, true, 416), (59, true, 2), (60, true, 129), (61, true, 139), (63, true, 129), (64, true, 2), (65, true, 2), (66, true, 418), (67, true, 129), (68, true, 3), (70, true, 134), (71, true, 129), (72, true, 129), (74, true, 100), (75, true, 29), (78, true, 2), (79, true, 206), (80, true, 487), (81, true, 543), (82, true, 545), (83, true, 495), (84, true, 416), (85, true, 266), (88, true, 137), (89, true, 137), (92, true, 129), (93, true, 137), (94, true, 129), (95, true, 129), (96, true, 137), (97, true, 129), (98, true, 129), (99, true, 129), (100, true, 137), (101, true, 129), (103, true, 71), (105, true, 58), (107, true, 8), (109, true, 416), (110, true, 414), (112, true, 482), (113, true, 840), (114, true, 345), (115, false, 624)])
    (bcert := [(1132, false, 129), (1133, false, 129), (1134, false, 129), (1164, false, 129), (1165, false, 129), (1166, false, 129), (1196, false, 129), (1198, false, 129), (1260, false, 129), (1261, false, 121), (1262, false, 129), (1292, false, 129), (1293, false, 121), (1294, false, 129), (1380, false, 137), (1381, false, 137), (1382, false, 137), (1384, false, 137), (1385, false, 137), (1396, false, 137), (1397, false, 137), (1398, false, 66), (1400, false, 137), (1401, false, 137), (1412, false, 137), (1414, false, 137), (1444, false, 137), (1446, false, 137), (1448, false, 137), (1460, false, 137), (1462, false, 66), (1464, false, 137), (1508, false, 137), (1509, false, 137), (1510, false, 8), (1512, false, 137), (1513, false, 137), (1524, false, 137), (1525, false, 137), (1526, false, 8), (1528, false, 137), (1529, false, 137), (1540, false, 8), (1542, false, 8), (1572, false, 137), (1574, false, 8), (1576, false, 137), (1588, false, 137), (1590, false, 8), (1592, false, 137)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R247J149t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
