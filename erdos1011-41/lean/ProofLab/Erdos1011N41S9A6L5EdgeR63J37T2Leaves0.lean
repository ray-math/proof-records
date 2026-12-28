import ProofLab.Erdos1011N41S9A6L5EdgeR63J37T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse0)
    (cert := [(0, true, 112), (1, true, 21), (6, true, 91), (8, true, 35), (9, true, 21), (10, true, 21), (11, true, 84), (12, true, 28), (13, true, 28), (14, true, 28), (15, true, 119), (16, true, 119), (17, true, 119), (18, true, 7), (19, true, 7), (20, true, 35), (21, true, 28), (22, true, 14), (23, true, 56), (24, true, 56), (25, true, 28), (26, true, 28), (28, true, 8), (31, true, 1505), (33, true, 77), (34, true, 77), (35, true, 77), (36, true, 77), (37, true, 56), (38, true, 56), (39, true, 56), (40, true, 77), (41, true, 8), (42, true, 77), (43, true, 77), (44, true, 77), (45, true, 56), (46, true, 56), (47, true, 56), (48, true, 77), (50, true, 8), (51, true, 77), (52, true, 77), (53, true, 77), (54, true, 112), (56, true, 56), (58, true, 8), (59, true, 119), (60, true, 7), (61, true, 42), (64, true, 168), (65, true, 77), (66, true, 8), (69, true, 8), (71, true, 28), (72, true, 12), (73, true, 20), (74, true, 28), (75, true, 12), (76, true, 20), (77, true, 77), (78, true, 77), (79, true, 77), (80, true, 4), (81, true, 52), (83, true, 112), (84, true, 119), (85, true, 28), (86, true, 84), (87, true, 77), (88, true, 77), (89, true, 77), (90, true, 77), (91, true, 77), (92, true, 77), (93, true, 77), (94, true, 77), (95, true, 77), (96, true, 77), (97, true, 77), (98, true, 77), (99, true, 77), (100, true, 77), (101, true, 77), (102, true, 77), (103, true, 77), (104, true, 77), (105, true, 7), (106, true, 7), (107, false, 1505)])
    (bcert := [(1188, false, 84), (1189, false, 84), (1190, false, 84), (1192, false, 84), (1193, false, 77), (1196, false, 84), (1197, false, 84), (1198, false, 84), (1204, false, 84), (1206, false, 84), (1220, false, 84), (1221, false, 77), (1222, false, 77), (1224, false, 84), (1225, false, 77), (1228, false, 84), (1229, false, 77), (1230, false, 77), (1252, false, 84), (1253, false, 84), (1254, false, 84), (1256, false, 84), (1257, false, 77), (1260, false, 84), (1261, false, 84), (1262, false, 84), (1268, false, 84), (1270, false, 84), (1284, false, 84), (1285, false, 77), (1286, false, 77), (1288, false, 84), (1289, false, 77), (1292, false, 84), (1293, false, 77), (1294, false, 77), (1316, false, 84), (1317, false, 84), (1318, false, 84), (1320, false, 84), (1321, false, 77), (1324, false, 84), (1325, false, 84), (1326, false, 84), (1332, false, 84), (1334, false, 84), (1348, false, 84), (1349, false, 77), (1350, false, 77), (1352, false, 84), (1353, false, 77), (1356, false, 84), (1357, false, 77), (1358, false, 77), (1380, false, 7), (1381, false, 7), (1382, false, 7), (1384, false, 7), (1388, false, 7), (1389, false, 7), (1390, false, 7), (1396, false, 7), (1398, false, 7), (1412, false, 7), (1416, false, 7), (1420, false, 7), (1444, false, 7), (1445, false, 7), (1446, false, 7), (1448, false, 7), (1452, false, 7), (1453, false, 7), (1454, false, 7), (1460, false, 7), (1462, false, 7), (1476, false, 7), (1480, false, 7), (1484, false, 7), (1508, false, 7), (1509, false, 7), (1510, false, 7), (1512, false, 7), (1516, false, 7), (1517, false, 7), (1518, false, 7), (1524, false, 7), (1526, false, 7), (1540, false, 7), (1544, false, 7), (1548, false, 7), (1572, false, 7), (1573, false, 7), (1574, false, 7), (1576, false, 7), (1580, false, 7), (1581, false, 7), (1582, false, 7), (1588, false, 7), (1590, false, 7), (1604, false, 7), (1608, false, 7), (1612, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 63 37 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(421, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse0)
    (cert := [(0, true, 2), (2, true, 4), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 4), (7, true, 4), (9, true, 4), (11, true, 6), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (27, true, 4), (28, true, 4), (29, true, 2), (30, true, 60), (32, true, 2), (41, true, 10), (49, true, 10), (54, true, 4), (55, true, 4), (56, true, 2), (57, true, 10), (59, true, 4), (60, true, 4), (61, true, 2), (62, true, 4), (63, true, 4), (64, true, 2), (67, true, 10), (68, true, 2), (69, true, 4), (70, true, 4), (73, true, 20), (82, true, 5), (84, true, 4), (85, true, 4), (107, true, 2), (110, false, 60)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
