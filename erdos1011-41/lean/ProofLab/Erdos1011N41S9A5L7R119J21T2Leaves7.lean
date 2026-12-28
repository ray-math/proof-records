import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse7)
    (cert := [(0, true, 295), (1, true, 162), (3, true, 295), (4, true, 214), (5, true, 133), (6, true, 295), (7, true, 214), (8, true, 295), (9, true, 214), (10, true, 18), (11, true, 81), (12, true, 116), (15, true, 104), (16, true, 116), (18, true, 214), (19, true, 116), (21, true, 214), (22, true, 509), (26, true, 214), (27, true, 214), (28, true, 54), (29, true, 62), (31, true, 104), (32, true, 116), (33, true, 116), (34, true, 98), (35, true, 18), (39, true, 104), (40, true, 185), (41, true, 142), (44, true, 206), (45, true, 104), (46, true, 104), (48, true, 214), (49, true, 116), (51, true, 6), (52, true, 116), (54, true, 36), (55, true, 214), (56, true, 98), (57, true, 29), (58, true, 52), (59, true, 116), (61, true, 98), (62, true, 98), (63, true, 63), (64, true, 89), (65, true, 52), (67, true, 64), (69, true, 295), (70, true, 214), (71, true, 243), (72, true, 81), (73, true, 81), (74, true, 81), (75, true, 81), (76, true, 81), (77, true, 81), (78, false, 214), (79, true, 723), (82, true, 214), (83, true, 214)])
    (bcert := [(1132, false, 162), (1133, false, 162), (1134, false, 162), (1164, false, 162), (1165, false, 162), (1166, false, 162), (1196, false, 162), (1198, false, 162), (1252, false, 162), (1253, false, 162), (1254, false, 162), (1256, false, 162), (1257, false, 162), (1260, false, 81), (1262, false, 81), (1268, false, 162), (1269, false, 162), (1270, false, 81), (1272, false, 162), (1273, false, 162), (1284, false, 162), (1285, false, 81), (1286, false, 162), (1288, false, 81), (1289, false, 81), (1292, false, 81), (1294, false, 81), (1316, false, 162), (1318, false, 162), (1320, false, 162), (1324, false, 81), (1326, false, 81), (1332, false, 162), (1334, false, 81), (1336, false, 162), (1380, false, 162), (1381, false, 162), (1382, false, 162), (1384, false, 162), (1385, false, 162), (1388, false, 81), (1390, false, 81), (1396, false, 162), (1397, false, 162), (1398, false, 81), (1400, false, 162), (1401, false, 162), (1412, false, 162), (1413, false, 81), (1414, false, 162), (1416, false, 81), (1417, false, 81), (1420, false, 81), (1422, false, 81), (1444, false, 162), (1446, false, 162), (1448, false, 162), (1452, false, 81), (1454, false, 81), (1460, false, 162), (1462, false, 81), (1464, false, 162), (1508, false, 81), (1509, false, 81), (1510, false, 81), (1512, false, 81), (1513, false, 81), (1524, false, 81), (1525, false, 81), (1528, false, 81), (1529, false, 81), (1540, false, 81), (1542, false, 81), (1572, false, 81), (1574, false, 81), (1576, false, 81), (1588, false, 81), (1592, false, 81)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse7)
    (cert := [(0, true, 8), (1, true, 12), (2, true, 4), (3, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (13, true, 5), (14, true, 8), (17, true, 5), (19, true, 2), (20, true, 3), (21, true, 12), (22, true, 12), (23, true, 12), (24, true, 12), (25, true, 12), (28, true, 5), (30, true, 8), (32, true, 5), (33, true, 5), (36, true, 5), (37, true, 4), (38, true, 4), (40, true, 8), (41, true, 7), (42, true, 1), (43, true, 7), (44, true, 2), (45, true, 8), (46, true, 4), (47, true, 4), (49, true, 8), (50, true, 12), (52, true, 5), (53, true, 3), (55, true, 7), (56, true, 7), (60, true, 5), (61, true, 10), (63, true, 7), (65, true, 1), (66, true, 4), (68, true, 1), (69, true, 12), (70, true, 12), (79, true, 24), (81, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
