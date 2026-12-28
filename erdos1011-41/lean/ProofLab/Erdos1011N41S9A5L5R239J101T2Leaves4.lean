import ProofLab.Erdos1011N41S9A5L5R239J101T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse4)
    (cert := [(0, true, 2135), (1, true, 235), (4, true, 1020), (7, true, 1935), (10, true, 1425), (11, true, 915), (12, true, 475), (13, true, 1425), (15, true, 475), (16, true, 950), (17, true, 200), (18, true, 200), (20, true, 200), (22, true, 200), (23, true, 950), (24, true, 200), (25, true, 5), (26, true, 195), (27, true, 200), (28, true, 200), (29, true, 200), (30, true, 200), (31, true, 200), (32, true, 170), (33, true, 30), (34, true, 200), (35, true, 950), (36, true, 950), (37, true, 848), (38, true, 848), (39, true, 1154), (44, true, 1425), (45, true, 1425), (46, true, 510), (49, true, 510), (53, true, 1425), (54, true, 475), (57, true, 505), (58, true, 5), (59, true, 475), (61, true, 1425), (62, true, 950), (63, true, 848), (64, true, 1154), (65, true, 848), (66, true, 173), (67, true, 2073), (68, true, 510), (69, true, 510), (70, true, 410), (71, true, 100), (72, true, 510), (73, true, 510), (74, true, 510), (75, true, 510), (76, true, 305), (77, true, 205), (79, true, 950), (80, true, 2135), (81, true, 2135), (82, true, 2135), (83, true, 2135), (84, true, 2135), (85, true, 1425), (86, true, 1220), (87, true, 510), (88, true, 510), (89, true, 510), (90, true, 510), (91, true, 510), (92, true, 510), (93, true, 510), (94, true, 510), (95, true, 510), (96, true, 510), (97, true, 510), (98, true, 710), (99, true, 510), (100, true, 510), (101, true, 200), (103, true, 2850)])
    (bcert := [(1140, false, 510), (1142, false, 510), (1144, false, 510), (1172, false, 510), (1176, false, 510), (1204, false, 510), (1208, false, 510), (1236, false, 510), (1240, false, 510), (1268, false, 510), (1270, false, 510), (1380, false, 710), (1381, false, 710), (1382, false, 710), (1384, false, 710), (1385, false, 710), (1388, false, 710), (1390, false, 710), (1412, false, 710), (1413, false, 710), (1414, false, 200), (1416, false, 710), (1417, false, 710), (1444, false, 710), (1445, false, 710), (1446, false, 200), (1448, false, 710), (1449, false, 710), (1476, false, 710), (1477, false, 710), (1478, false, 200), (1480, false, 710), (1481, false, 710), (1508, false, 710), (1509, false, 200), (1510, false, 710), (1512, false, 200), (1513, false, 200), (1516, false, 710), (1518, false, 710), (1540, false, 200), (1541, false, 200), (1542, false, 200), (1544, false, 200), (1545, false, 200), (1572, false, 200), (1573, false, 200), (1574, false, 200), (1576, false, 200), (1577, false, 200), (1604, false, 200), (1605, false, 200), (1606, false, 200), (1608, false, 200)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse4)
    (cert := [(2, true, 8), (3, true, 2), (5, true, 5), (6, true, 5), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (13, true, 10), (14, true, 5), (16, true, 5), (19, true, 2), (21, true, 2), (23, true, 5), (35, true, 5), (36, true, 5), (37, true, 5), (38, true, 5), (39, true, 5), (40, true, 2), (41, true, 10), (42, true, 5), (43, true, 10), (47, true, 2), (48, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 6), (55, true, 6), (56, true, 2), (59, true, 6), (60, true, 4), (61, true, 2), (62, true, 5), (63, true, 5), (64, true, 5), (65, true, 5), (67, true, 10), (78, true, 2), (79, true, 3), (80, true, 5), (81, true, 5), (84, true, 5), (85, true, 8), (102, true, 25)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
