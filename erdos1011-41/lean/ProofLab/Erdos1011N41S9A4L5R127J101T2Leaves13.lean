import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse13)
    (cert := [(2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (23, true, 2), (24, true, 2), (31, true, 2), (32, true, 18), (34, true, 2), (35, true, 2), (37, true, 2), (47, true, 4), (51, true, 4), (56, true, 2), (58, true, 4), (71, true, 1), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (92, true, 2), (93, false, 2), (96, false, 20)])
    (bcert := [(492, false, 4), (500, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(358, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse13)
    (cert := [(0, true, 146), (1, true, 26), (4, true, 240), (5, true, 16), (9, true, 120), (10, true, 10), (11, true, 22), (12, true, 26), (13, true, 26), (15, true, 214), (16, true, 214), (17, true, 4), (18, true, 214), (19, true, 26), (20, true, 26), (22, true, 26), (23, true, 26), (24, true, 26), (25, true, 4), (26, true, 94), (27, true, 4), (28, true, 94), (29, true, 4), (30, true, 4), (31, true, 26), (33, true, 1190), (34, true, 26), (36, true, 26), (37, true, 26), (38, true, 1070), (39, true, 4), (40, true, 94), (41, true, 4), (42, true, 94), (43, true, 2), (44, true, 2), (45, true, 4), (46, true, 52), (48, true, 4), (49, true, 52), (50, true, 26), (52, true, 6), (53, true, 46), (54, true, 120), (55, true, 1190), (56, true, 240), (57, true, 52), (59, true, 4), (60, true, 26), (61, true, 4), (62, true, 10), (63, true, 16), (64, true, 4), (65, true, 26), (66, true, 4), (67, true, 14), (68, true, 12), (69, true, 4), (70, true, 2), (71, true, 11), (72, true, 240), (73, true, 240), (74, true, 146), (75, true, 146), (76, true, 236), (77, true, 26), (78, true, 146), (79, true, 94), (80, true, 94), (81, true, 94), (82, true, 94), (83, true, 26), (84, true, 26), (85, true, 26), (86, true, 26), (87, true, 26), (88, true, 26), (89, true, 26), (90, true, 120), (91, true, 94), (92, true, 26), (93, false, 1096), (95, true, 1498), (96, true, 1164)])
    (bcert := [(1252, false, 120), (1253, false, 120), (1254, false, 120), (1256, false, 120), (1257, false, 26), (1260, false, 120), (1262, false, 120), (1268, false, 120), (1270, false, 120), (1272, false, 120), (1284, false, 120), (1285, false, 120), (1288, false, 26), (1289, false, 26), (1300, false, 26), (1304, false, 26), (1316, false, 120), (1317, false, 120), (1320, false, 26), (1321, false, 26), (1332, false, 26), (1336, false, 26), (1348, false, 120), (1349, false, 120), (1352, false, 26), (1364, false, 26), (1380, false, 120), (1381, false, 120), (1382, false, 120), (1384, false, 120), (1385, false, 26), (1388, false, 120), (1390, false, 120), (1396, false, 120), (1398, false, 120), (1400, false, 120), (1412, false, 120), (1413, false, 120), (1416, false, 26), (1417, false, 26), (1428, false, 26), (1432, false, 26), (1444, false, 120), (1445, false, 120), (1448, false, 26), (1449, false, 26), (1460, false, 26), (1464, false, 26), (1476, false, 120), (1477, false, 120), (1480, false, 26), (1492, false, 26), (1508, false, 94), (1509, false, 94), (1510, false, 94), (1512, false, 94), (1516, false, 94), (1518, false, 94), (1524, false, 94), (1526, false, 94), (1528, false, 94), (1540, false, 94), (1541, false, 94), (1572, false, 94), (1573, false, 94), (1604, false, 94)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
