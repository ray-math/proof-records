import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse12

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse12)
    (cert := [(0, true, 18), (1, true, 12), (2, true, 6), (3, true, 6), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 4), (8, true, 6), (9, true, 6), (10, true, 9), (11, true, 6), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 3), (17, true, 6), (18, true, 54), (21, true, 9), (23, true, 9), (26, true, 9), (27, true, 12), (28, true, 8), (29, true, 8), (30, true, 24), (31, true, 4), (32, true, 9), (33, true, 3), (34, true, 6), (35, true, 9), (36, true, 3), (37, true, 6), (38, true, 4), (39, true, 14), (40, true, 6), (41, true, 9), (43, true, 4), (44, true, 20), (45, true, 6), (46, true, 10), (48, true, 8), (49, true, 16), (50, true, 6), (51, true, 9), (52, true, 6), (53, true, 3), (55, true, 6), (57, true, 9), (61, true, 9), (63, true, 6), (65, true, 9), (66, true, 1), (67, true, 7), (69, true, 18), (70, true, 18), (71, true, 18), (72, true, 18), (73, true, 9), (74, true, 12), (75, true, 12), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 12), (83, false, 4), (84, true, 16), (85, false, 32), (86, false, 54)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 6), (1288, false, 6), (1289, false, 6), (1292, false, 6), (1293, false, 6), (1294, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1320, false, 6), (1321, false, 6), (1324, false, 6), (1325, false, 6), (1326, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 6), (1352, false, 6), (1356, false, 6), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1385, false, 6), (1388, false, 6), (1389, false, 6), (1390, false, 6), (1396, false, 6), (1398, false, 6), (1412, false, 6), (1413, false, 6), (1414, false, 6), (1416, false, 6), (1417, false, 6), (1420, false, 6), (1421, false, 6), (1422, false, 6), (1444, false, 6), (1445, false, 6), (1446, false, 6), (1448, false, 6), (1449, false, 6), (1452, false, 6), (1453, false, 6), (1454, false, 6), (1476, false, 6), (1477, false, 6), (1478, false, 6), (1480, false, 6), (1484, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse12)
    (cert := [(0, true, 315), (1, true, 189), (2, true, 126), (4, true, 189), (5, true, 189), (6, true, 189), (7, true, 161), (8, true, 126), (9, true, 126), (10, true, 81), (11, true, 63), (12, true, 63), (13, true, 175), (14, true, 175), (15, true, 175), (17, true, 81), (19, true, 189), (20, true, 81), (22, true, 81), (24, true, 54), (25, true, 27), (27, true, 189), (28, true, 175), (29, true, 175), (30, true, 714), (31, true, 161), (32, true, 81), (34, true, 81), (35, true, 81), (36, true, 27), (37, true, 54), (38, true, 140), (39, true, 301), (40, true, 84), (42, true, 81), (44, true, 525), (45, true, 140), (46, true, 140), (47, true, 70), (48, true, 364), (49, true, 350), (50, true, 126), (51, true, 81), (54, true, 81), (55, true, 126), (56, true, 27), (58, true, 54), (59, true, 54), (60, true, 27), (62, true, 126), (64, true, 81), (67, true, 81), (68, true, 94), (69, true, 315), (70, true, 315), (71, true, 315), (72, true, 315), (73, true, 234), (74, true, 189), (75, true, 252), (76, true, 126), (77, true, 126), (78, true, 126), (79, true, 126), (80, true, 126), (81, true, 126), (82, true, 189), (83, false, 161), (84, true, 539), (85, false, 889), (86, true, 189)])
    (bcert := [(1252, false, 126), (1253, false, 126), (1254, false, 126), (1256, false, 126), (1257, false, 126), (1260, false, 126), (1261, false, 126), (1262, false, 126), (1268, false, 126), (1270, false, 126), (1284, false, 126), (1285, false, 126), (1286, false, 126), (1288, false, 126), (1289, false, 126), (1292, false, 126), (1293, false, 126), (1294, false, 126), (1316, false, 126), (1317, false, 126), (1318, false, 126), (1320, false, 126), (1321, false, 126), (1324, false, 126), (1325, false, 126), (1326, false, 126), (1348, false, 126), (1349, false, 126), (1350, false, 126), (1352, false, 126), (1356, false, 126), (1380, false, 126), (1381, false, 126), (1382, false, 126), (1384, false, 126), (1385, false, 126), (1388, false, 126), (1389, false, 126), (1390, false, 126), (1396, false, 126), (1398, false, 126), (1412, false, 126), (1413, false, 126), (1414, false, 126), (1416, false, 126), (1417, false, 126), (1420, false, 126), (1421, false, 126), (1422, false, 126), (1444, false, 126), (1445, false, 126), (1446, false, 126), (1448, false, 126), (1449, false, 126), (1452, false, 126), (1453, false, 126), (1454, false, 126), (1476, false, 126), (1477, false, 126), (1478, false, 126), (1480, false, 126), (1484, false, 126)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse12_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
