import ProofLab.Erdos1011N41S9A4L5R127J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse7)
    (cert := [(0, true, 3), (1, true, 2), (2, true, 3), (3, true, 3), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (10, true, 1), (11, true, 1), (12, true, 2), (15, true, 1), (16, true, 1), (20, true, 2), (22, true, 18), (23, true, 14), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (31, true, 14), (35, true, 3), (36, true, 3), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (43, true, 4), (44, true, 4), (45, true, 3), (46, true, 1), (47, true, 1), (49, true, 1), (51, true, 3), (52, true, 4), (54, true, 2), (55, true, 3), (57, true, 1), (59, true, 1), (60, true, 2), (61, true, 3), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (70, true, 1), (73, true, 4), (74, true, 4), (75, true, 1), (76, true, 17), (77, true, 4), (78, true, 2), (79, true, 2), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (92, false, 14), (93, true, 6), (94, true, 5), (95, true, 6), (96, true, 18), (97, false, 2), (100, false, 14)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R127J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 127 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(486, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(280, (1 : Int))], some (1 : Int), none⟩, ⟨[(296, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R127J101t2_sparse7)
    (cert := [(0, true, 20), (1, true, 11), (2, true, 12), (3, true, 12), (5, true, 12), (6, true, 12), (7, true, 8), (9, true, 8), (12, true, 6), (13, true, 4), (14, true, 4), (17, true, 1), (18, true, 1), (19, true, 1), (21, true, 6), (22, true, 16), (24, true, 12), (25, true, 6), (27, true, 4), (28, true, 6), (30, true, 6), (31, true, 42), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 20), (36, true, 19), (37, true, 6), (38, true, 6), (39, true, 6), (41, true, 4), (42, true, 2), (43, true, 17), (44, true, 19), (45, true, 6), (46, true, 13), (48, true, 1), (49, true, 7), (50, true, 2), (51, true, 19), (52, true, 20), (53, true, 2), (54, true, 6), (56, true, 6), (58, true, 8), (60, true, 6), (62, true, 6), (63, true, 4), (64, true, 4), (68, true, 6), (69, true, 1), (71, true, 4), (72, true, 1), (73, true, 20), (74, true, 20), (75, true, 14), (76, true, 20), (77, true, 20), (78, true, 12), (79, true, 16), (81, true, 8), (83, true, 8), (86, true, 8), (88, true, 8), (89, true, 8), (90, true, 8), (92, false, 42), (93, true, 39), (94, true, 26), (95, true, 23), (96, true, 16), (97, false, 4), (100, true, 12)])
    (bcert := [(1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1272, false, 8), (1284, false, 8), (1285, false, 8), (1286, false, 8), (1288, false, 8), (1289, false, 8), (1300, false, 8), (1302, false, 8), (1304, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1320, false, 8), (1321, false, 8), (1332, false, 8), (1334, false, 8), (1336, false, 8), (1348, false, 8), (1349, false, 8), (1350, false, 8), (1352, false, 8), (1364, false, 8), (1380, false, 8), (1381, false, 8), (1382, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1390, false, 8), (1396, false, 8), (1398, false, 8), (1400, false, 8), (1412, false, 8), (1413, false, 8), (1414, false, 8), (1416, false, 8), (1417, false, 8), (1428, false, 8), (1430, false, 8), (1432, false, 8), (1444, false, 8), (1445, false, 8), (1446, false, 8), (1448, false, 8), (1449, false, 8), (1460, false, 8), (1462, false, 8), (1464, false, 8), (1476, false, 8), (1477, false, 8), (1478, false, 8), (1480, false, 8), (1492, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R127J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
