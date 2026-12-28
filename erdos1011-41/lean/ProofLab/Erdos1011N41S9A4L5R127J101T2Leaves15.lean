import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse15)
    (cert := [(0, true, 591), (1, true, 196), (2, true, 4), (5, true, 120), (6, true, 124), (7, true, 268), (8, true, 244), (9, true, 244), (10, true, 251), (11, true, 48), (12, true, 72), (13, true, 48), (14, true, 72), (15, true, 165), (16, true, 48), (17, true, 72), (18, true, 68), (19, true, 68), (20, true, 68), (21, true, 79), (22, true, 86), (23, true, 942), (26, true, 165), (28, true, 165), (30, true, 165), (31, true, 330), (32, true, 68), (33, true, 495), (34, true, 68), (35, true, 68), (36, true, 292), (37, true, 272), (38, true, 248), (39, true, 495), (40, true, 165), (44, true, 165), (46, true, 165), (48, true, 165), (49, true, 148), (51, true, 164), (52, true, 165), (54, true, 224), (55, true, 88), (57, true, 48), (60, true, 136), (62, true, 112), (63, true, 200), (64, true, 136), (66, true, 165), (67, true, 158), (68, true, 7), (69, true, 48), (70, true, 24), (71, true, 165), (75, true, 165), (76, true, 48), (77, true, 24), (78, true, 165), (80, true, 68), (82, true, 43), (83, true, 11), (84, true, 611), (85, true, 615), (86, true, 591), (87, true, 591), (88, true, 450), (89, true, 244), (90, true, 120), (91, true, 48), (92, true, 48), (93, true, 24), (94, true, 48), (95, true, 24), (96, true, 48), (97, true, 48), (98, true, 24), (99, true, 24), (100, true, 48), (101, true, 24), (102, true, 330), (103, true, 812), (104, false, 942), (105, true, 495), (106, true, 495)])
    (bcert := [(1252, false, 72), (1253, false, 72), (1254, false, 72), (1256, false, 72), (1257, false, 48), (1260, false, 72), (1262, false, 72), (1268, false, 72), (1270, false, 72), (1272, false, 48), (1284, false, 72), (1285, false, 72), (1286, false, 48), (1288, false, 48), (1289, false, 48), (1300, false, 24), (1304, false, 24), (1316, false, 72), (1317, false, 72), (1318, false, 48), (1320, false, 48), (1321, false, 48), (1332, false, 24), (1336, false, 24), (1348, false, 72), (1349, false, 72), (1350, false, 48), (1352, false, 48), (1364, false, 24), (1380, false, 72), (1381, false, 72), (1382, false, 72), (1384, false, 72), (1385, false, 48), (1388, false, 72), (1390, false, 72), (1396, false, 72), (1398, false, 72), (1400, false, 48), (1412, false, 72), (1413, false, 72), (1414, false, 48), (1416, false, 48), (1417, false, 48), (1428, false, 24), (1432, false, 24), (1444, false, 72), (1445, false, 72), (1446, false, 48), (1448, false, 48), (1449, false, 48), (1460, false, 24), (1464, false, 24), (1476, false, 72), (1477, false, 72), (1478, false, 48), (1480, false, 48), (1492, false, 24), (1508, false, 24), (1509, false, 24), (1510, false, 24), (1512, false, 24), (1516, false, 24), (1518, false, 24), (1524, false, 24), (1526, false, 24), (1540, false, 24), (1541, false, 24), (1572, false, 24), (1573, false, 24), (1604, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse15)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (4, true, 14), (5, true, 7), (7, true, 14), (8, true, 14), (9, true, 14), (15, true, 6), (18, true, 7), (19, true, 7), (20, true, 7), (22, true, 6), (24, true, 14), (25, true, 6), (27, true, 6), (29, true, 6), (31, true, 14), (32, true, 7), (34, true, 7), (35, true, 7), (36, true, 14), (38, true, 14), (41, true, 4), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 6), (47, true, 6), (50, true, 7), (51, true, 14), (52, true, 4), (53, true, 2), (54, true, 7), (55, true, 7), (56, true, 7), (58, true, 7), (59, true, 7), (61, true, 7), (64, true, 14), (65, true, 4), (66, true, 2), (67, true, 6), (72, true, 6), (73, true, 2), (74, true, 4), (79, true, 6), (80, true, 6), (81, true, 1), (86, true, 14), (87, true, 14), (88, true, 8), (102, true, 14), (103, true, 28), (104, true, 14), (105, false, 28)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
