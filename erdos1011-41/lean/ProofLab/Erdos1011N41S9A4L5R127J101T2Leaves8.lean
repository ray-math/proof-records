import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse8)
    (cert := [(21, true, 1), (25, true, 1), (26, true, 1), (52, true, 1), (88, true, 1), (92, false, 1), (93, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse8)
    (cert := [(0, true, 176), (1, true, 72), (2, true, 136), (3, true, 224), (4, true, 224), (5, true, 120), (6, true, 8), (7, true, 48), (8, true, 32), (9, true, 8), (10, true, 48), (11, true, 32), (12, true, 75), (13, true, 8), (14, true, 48), (15, true, 16), (16, true, 16), (17, true, 48), (18, true, 48), (19, true, 48), (20, true, 75), (22, true, 224), (23, true, 240), (24, true, 224), (27, true, 400), (28, true, 21), (29, true, 54), (30, true, 176), (31, true, 75), (32, true, 75), (33, true, 498), (34, true, 48), (35, true, 48), (36, true, 48), (37, true, 144), (38, true, 120), (39, true, 75), (40, true, 8), (41, true, 75), (42, true, 8), (43, true, 75), (44, true, 54), (45, true, 21), (46, true, 112), (47, true, 32), (48, true, 75), (49, true, 144), (50, true, 56), (51, true, 96), (53, true, 16), (54, true, 144), (55, true, 96), (56, true, 75), (57, true, 33), (58, true, 42), (59, true, 48), (60, true, 75), (61, true, 12), (62, true, 63), (63, true, 48), (64, true, 75), (65, true, 27), (66, true, 21), (67, true, 176), (68, true, 101), (69, true, 288), (70, true, 288), (71, true, 304), (72, true, 96), (73, true, 120), (74, true, 8), (75, true, 8), (76, true, 56), (77, true, 48), (78, true, 48), (79, true, 48), (80, true, 56), (81, true, 8), (82, true, 16), (83, true, 8), (84, true, 48), (85, true, 8), (86, false, 498), (87, true, 264), (88, true, 16), (90, true, 400), (91, false, 176), (92, true, 688)])
    (bcert := [(1252, false, 72), (1253, false, 72), (1254, false, 72), (1256, false, 72), (1257, false, 64), (1260, false, 72), (1262, false, 72), (1268, false, 72), (1270, false, 72), (1272, false, 64), (1284, false, 72), (1285, false, 72), (1286, false, 56), (1288, false, 64), (1289, false, 64), (1292, false, 8), (1294, false, 8), (1300, false, 56), (1302, false, 40), (1304, false, 56), (1316, false, 72), (1317, false, 72), (1318, false, 56), (1320, false, 64), (1321, false, 64), (1324, false, 8), (1326, false, 8), (1332, false, 56), (1334, false, 40), (1336, false, 56), (1348, false, 72), (1349, false, 72), (1350, false, 56), (1352, false, 64), (1356, false, 8), (1364, false, 56), (1380, false, 64), (1381, false, 64), (1382, false, 64), (1384, false, 64), (1385, false, 56), (1388, false, 64), (1390, false, 64), (1396, false, 64), (1398, false, 64), (1400, false, 48), (1412, false, 64), (1413, false, 56), (1414, false, 48), (1416, false, 48), (1417, false, 48), (1428, false, 48), (1430, false, 32), (1432, false, 40), (1444, false, 64), (1445, false, 56), (1446, false, 48), (1448, false, 48), (1449, false, 48), (1460, false, 48), (1462, false, 32), (1464, false, 40), (1476, false, 64), (1477, false, 56), (1478, false, 48), (1480, false, 48), (1492, false, 48), (1508, false, 16), (1509, false, 8), (1510, false, 16), (1512, false, 8), (1516, false, 16), (1518, false, 16), (1524, false, 16), (1526, false, 16), (1540, false, 16), (1541, false, 8), (1572, false, 16), (1573, false, 8), (1604, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
