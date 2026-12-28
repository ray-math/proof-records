import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse9)
    (cert := [(0, true, 3), (1, true, 1), (2, true, 1), (3, true, 3), (4, true, 3), (5, true, 2), (7, true, 1), (8, true, 1), (9, true, 1), (11, true, 1), (12, true, 2), (13, true, 1), (15, true, 1), (16, true, 2), (18, true, 6), (19, true, 4), (21, true, 2), (23, true, 2), (24, true, 3), (25, true, 2), (27, true, 2), (28, true, 11), (29, true, 3), (30, true, 3), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (36, true, 4), (37, true, 4), (38, true, 2), (39, true, 2), (41, true, 3), (42, true, 4), (43, true, 2), (45, true, 2), (48, true, 2), (49, true, 2), (53, true, 2), (54, true, 1), (56, true, 4), (57, true, 8), (58, true, 1), (59, true, 3), (60, true, 4), (61, true, 1), (62, true, 1), (71, true, 1), (72, true, 1), (73, false, 11), (74, true, 6), (75, true, 5), (76, true, 6), (77, true, 6), (78, true, 5), (81, false, 4)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1512, false, 1), (1516, false, 1), (1518, false, 1), (1524, false, 1), (1526, false, 1), (1528, false, 1), (1540, false, 1), (1541, false, 1), (1542, false, 1), (1572, false, 1), (1573, false, 1), (1574, false, 1), (1604, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse9)
    (cert := [(0, true, 48), (1, true, 8), (2, true, 12), (3, true, 38), (4, true, 32), (5, true, 26), (6, true, 4), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 2), (11, true, 10), (12, true, 15), (13, true, 12), (14, true, 2), (15, true, 10), (17, true, 15), (18, true, 30), (20, true, 30), (22, true, 15), (23, true, 26), (24, true, 38), (26, true, 15), (27, true, 15), (28, true, 76), (29, true, 38), (30, true, 38), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 14), (35, true, 1), (36, true, 50), (37, true, 50), (38, true, 15), (39, true, 26), (40, true, 6), (41, true, 38), (42, true, 50), (43, true, 15), (44, true, 15), (46, true, 6), (47, true, 6), (48, true, 15), (49, true, 11), (50, true, 4), (51, true, 6), (52, true, 6), (53, true, 15), (54, true, 2), (55, true, 11), (56, true, 54), (57, true, 54), (58, true, 33), (59, true, 48), (60, true, 54), (61, true, 18), (62, true, 18), (63, true, 6), (64, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 6), (69, true, 6), (70, true, 6), (71, true, 12), (72, true, 6), (73, false, 76), (74, true, 76), (75, true, 62), (76, true, 74), (77, true, 30), (78, true, 64), (81, true, 30)])
    (bcert := [(1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 6), (1260, false, 12), (1262, false, 12), (1268, false, 12), (1270, false, 12), (1272, false, 6), (1284, false, 12), (1285, false, 12), (1286, false, 12), (1288, false, 6), (1289, false, 6), (1316, false, 12), (1317, false, 12), (1318, false, 12), (1320, false, 6), (1321, false, 6), (1348, false, 12), (1349, false, 12), (1350, false, 12), (1352, false, 6), (1380, false, 12), (1381, false, 12), (1382, false, 12), (1384, false, 12), (1385, false, 6), (1388, false, 12), (1390, false, 12), (1396, false, 12), (1398, false, 12), (1400, false, 6), (1412, false, 12), (1413, false, 12), (1414, false, 12), (1416, false, 6), (1417, false, 6), (1444, false, 12), (1445, false, 12), (1446, false, 12), (1448, false, 6), (1449, false, 6), (1476, false, 12), (1477, false, 12), (1478, false, 12), (1480, false, 6), (1508, false, 6), (1509, false, 6), (1510, false, 6), (1512, false, 6), (1516, false, 6), (1518, false, 6), (1524, false, 6), (1526, false, 6), (1540, false, 6), (1541, false, 6), (1542, false, 6), (1572, false, 6), (1573, false, 6), (1574, false, 6), (1604, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
