import ProofLab.Erdos1011N41S9A5L5R239J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], some (1 : Int), none⟩, ⟨[(440, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse2)
    (cert := [(32, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (88, false, 1), (89, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R239J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 239 101 2 ++ [⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(404, (1 : Int))], some (1 : Int), none⟩, ⟨[(408, (1 : Int))], some (1 : Int), none⟩, ⟨[(428, (1 : Int))], some (1 : Int), none⟩, ⟨[(436, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R239J101t2_sparse2)
    (cert := [(0, true, 2135), (1, true, 235), (2, true, 1020), (3, true, 1935), (4, true, 1425), (5, true, 915), (6, true, 475), (7, true, 1425), (8, true, 475), (9, true, 950), (10, true, 200), (11, true, 200), (12, true, 200), (13, true, 30), (14, true, 170), (15, true, 950), (16, true, 200), (17, true, 200), (18, true, 200), (19, true, 200), (20, true, 200), (21, true, 200), (22, true, 200), (23, true, 175), (24, true, 25), (25, true, 200), (26, true, 950), (27, true, 950), (28, true, 848), (29, true, 848), (30, true, 1154), (31, true, 510), (33, true, 1425), (34, true, 1425), (35, true, 510), (39, true, 1425), (40, true, 475), (41, true, 5), (42, true, 505), (43, true, 950), (44, true, 950), (45, true, 950), (46, true, 848), (47, true, 1154), (48, true, 848), (49, true, 173), (50, true, 2073), (51, true, 510), (52, true, 510), (53, true, 510), (54, true, 510), (55, true, 510), (56, true, 410), (57, true, 100), (58, true, 510), (59, true, 205), (60, true, 305), (61, true, 950), (62, true, 2135), (63, true, 2135), (64, true, 2135), (65, true, 2135), (66, true, 2135), (67, true, 1425), (68, true, 1220), (69, true, 510), (70, true, 510), (71, true, 510), (72, true, 510), (73, true, 510), (74, true, 510), (75, true, 510), (76, true, 510), (77, true, 510), (78, true, 510), (79, true, 510), (80, true, 710), (81, true, 510), (82, true, 510), (83, true, 200), (88, true, 2850)])
    (bcert := [(1140, false, 510), (1142, false, 510), (1144, false, 510), (1172, false, 510), (1176, false, 510), (1204, false, 510), (1208, false, 510), (1236, false, 510), (1240, false, 510), (1268, false, 510), (1270, false, 510), (1380, false, 710), (1381, false, 710), (1382, false, 710), (1384, false, 710), (1385, false, 710), (1388, false, 710), (1390, false, 710), (1412, false, 710), (1413, false, 710), (1414, false, 200), (1416, false, 710), (1417, false, 710), (1444, false, 710), (1445, false, 710), (1446, false, 200), (1448, false, 710), (1449, false, 710), (1476, false, 710), (1477, false, 710), (1478, false, 200), (1480, false, 710), (1481, false, 710), (1508, false, 710), (1509, false, 200), (1510, false, 710), (1512, false, 200), (1513, false, 200), (1516, false, 710), (1518, false, 710), (1540, false, 200), (1541, false, 200), (1542, false, 200), (1544, false, 200), (1545, false, 200), (1572, false, 200), (1573, false, 200), (1574, false, 200), (1576, false, 200), (1577, false, 200), (1604, false, 200), (1605, false, 200), (1606, false, 200), (1608, false, 200)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R239J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
