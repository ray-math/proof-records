import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse16)
    (cert := [(0, true, 200), (2, true, 16), (3, true, 120), (4, true, 120), (5, true, 120), (6, true, 120), (7, true, 120), (8, true, 80), (9, true, 80), (10, true, 65), (11, true, 40), (12, true, 40), (13, true, 16), (14, true, 16), (15, true, 16), (16, true, 65), (18, true, 686), (19, true, 486), (22, true, 65), (24, true, 80), (25, true, 65), (27, true, 65), (28, true, 120), (29, true, 16), (30, true, 16), (31, true, 16), (32, true, 200), (33, true, 184), (34, true, 65), (35, true, 20), (36, true, 45), (37, true, 65), (38, true, 55), (39, true, 10), (40, true, 136), (41, true, 65), (43, true, 64), (44, true, 72), (46, true, 80), (47, true, 32), (48, true, 184), (49, true, 184), (50, true, 200), (51, true, 32), (53, true, 65), (55, true, 25), (56, true, 40), (57, true, 80), (59, true, 65), (61, true, 30), (62, true, 35), (63, true, 80), (64, true, 65), (65, true, 5), (66, true, 11), (68, true, 44), (69, true, 135), (70, true, 686), (71, true, 200), (72, true, 200), (73, true, 200), (74, true, 120), (75, true, 160), (76, true, 80), (77, true, 80), (78, true, 80), (79, true, 80), (80, true, 80), (81, true, 80), (82, true, 120), (83, true, 384), (84, true, 686), (85, true, 432), (86, false, 80), (87, false, 486)])
    (bcert := [(1252, false, 80), (1253, false, 80), (1254, false, 80), (1256, false, 80), (1257, false, 80), (1260, false, 80), (1262, false, 80), (1268, false, 80), (1270, false, 80), (1272, false, 80), (1284, false, 80), (1285, false, 80), (1286, false, 80), (1288, false, 80), (1289, false, 80), (1300, false, 80), (1302, false, 80), (1304, false, 80), (1316, false, 80), (1317, false, 80), (1318, false, 80), (1320, false, 80), (1321, false, 80), (1332, false, 80), (1334, false, 80), (1336, false, 80), (1348, false, 80), (1349, false, 80), (1350, false, 80), (1352, false, 80), (1364, false, 80), (1380, false, 80), (1381, false, 80), (1382, false, 80), (1384, false, 80), (1385, false, 80), (1388, false, 80), (1390, false, 80), (1396, false, 80), (1398, false, 80), (1400, false, 80), (1412, false, 80), (1413, false, 80), (1414, false, 80), (1416, false, 80), (1417, false, 80), (1428, false, 80), (1430, false, 80), (1432, false, 80), (1444, false, 80), (1445, false, 80), (1446, false, 80), (1448, false, 80), (1449, false, 80), (1460, false, 80), (1462, false, 80), (1464, false, 80), (1476, false, 80), (1477, false, 80), (1478, false, 80), (1480, false, 80), (1492, false, 80)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse16)
    (cert := [(0, true, 70), (1, true, 14), (4, true, 28), (5, true, 42), (6, true, 42), (7, true, 42), (8, true, 28), (9, true, 28), (10, true, 13), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (15, true, 14), (17, true, 13), (20, true, 42), (21, true, 70), (23, true, 13), (24, true, 28), (26, true, 13), (27, true, 13), (28, true, 42), (29, true, 14), (30, true, 14), (31, true, 14), (32, true, 70), (33, true, 56), (34, true, 13), (35, true, 6), (36, true, 7), (37, true, 13), (38, true, 4), (39, true, 9), (40, true, 56), (42, true, 13), (43, true, 56), (45, true, 28), (47, true, 28), (48, true, 28), (49, true, 56), (50, true, 70), (52, true, 28), (54, true, 13), (55, true, 13), (57, true, 16), (58, true, 12), (60, true, 13), (61, true, 3), (62, true, 10), (63, true, 28), (64, true, 13), (66, true, 6), (67, true, 8), (68, true, 7), (69, true, 57), (70, true, 70), (71, true, 70), (72, true, 70), (73, true, 70), (74, true, 42), (75, true, 56), (76, true, 28), (77, true, 28), (78, true, 28), (79, true, 28), (80, true, 28), (81, true, 28), (82, true, 42), (83, true, 126), (85, true, 98), (86, false, 28), (87, true, 112)])
    (bcert := [(1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 28), (1260, false, 28), (1262, false, 28), (1268, false, 28), (1270, false, 28), (1272, false, 28), (1284, false, 28), (1285, false, 28), (1286, false, 28), (1288, false, 28), (1289, false, 28), (1300, false, 28), (1302, false, 28), (1304, false, 28), (1316, false, 28), (1317, false, 28), (1318, false, 28), (1320, false, 28), (1321, false, 28), (1332, false, 28), (1334, false, 28), (1336, false, 28), (1348, false, 28), (1349, false, 28), (1350, false, 28), (1352, false, 28), (1364, false, 28), (1380, false, 28), (1381, false, 28), (1382, false, 28), (1384, false, 28), (1385, false, 28), (1388, false, 28), (1390, false, 28), (1396, false, 28), (1398, false, 28), (1400, false, 28), (1412, false, 28), (1413, false, 28), (1414, false, 28), (1416, false, 28), (1417, false, 28), (1428, false, 28), (1430, false, 28), (1432, false, 28), (1444, false, 28), (1445, false, 28), (1446, false, 28), (1448, false, 28), (1449, false, 28), (1460, false, 28), (1462, false, 28), (1464, false, 28), (1476, false, 28), (1477, false, 28), (1478, false, 28), (1480, false, 28), (1492, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
