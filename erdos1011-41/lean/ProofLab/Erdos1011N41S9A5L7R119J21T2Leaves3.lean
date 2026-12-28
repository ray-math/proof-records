import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(424, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse3)
    (cert := [(0, true, 456), (1, true, 456), (2, true, 228), (3, true, 228), (4, true, 456), (5, true, 456), (6, true, 228), (7, true, 84), (8, true, 228), (9, true, 36), (10, true, 120), (11, true, 62), (12, true, 156), (13, true, 48), (17, true, 166), (18, true, 84), (19, true, 72), (20, true, 228), (21, true, 62), (22, true, 156), (23, true, 228), (24, true, 228), (25, true, 456), (26, true, 156), (27, true, 156), (28, true, 62), (29, true, 228), (30, true, 62), (31, true, 36), (32, true, 144), (33, true, 288), (34, true, 62), (35, true, 62), (36, true, 104), (37, true, 166), (38, true, 104), (39, true, 156), (40, true, 228), (41, true, 228), (42, true, 12), (43, true, 228), (44, true, 156), (45, true, 120), (46, true, 348), (47, true, 31), (48, true, 125), (49, true, 456), (50, true, 228), (51, true, 684), (52, true, 228), (53, true, 228), (54, true, 228), (55, true, 228), (56, true, 228), (57, true, 228), (61, false, 204), (65, true, 166), (67, true, 912), (68, true, 228)])
    (bcert := [(1132, false, 456), (1133, false, 456), (1134, false, 456), (1164, false, 456), (1165, false, 456), (1166, false, 456), (1196, false, 456), (1198, false, 456), (1252, false, 456), (1253, false, 456), (1254, false, 456), (1256, false, 456), (1257, false, 456), (1260, false, 228), (1262, false, 228), (1268, false, 456), (1269, false, 456), (1270, false, 228), (1272, false, 456), (1273, false, 456), (1284, false, 456), (1285, false, 228), (1286, false, 456), (1288, false, 228), (1289, false, 228), (1292, false, 228), (1294, false, 228), (1316, false, 456), (1318, false, 456), (1320, false, 456), (1324, false, 228), (1326, false, 228), (1332, false, 456), (1334, false, 228), (1336, false, 456), (1380, false, 456), (1381, false, 456), (1382, false, 456), (1384, false, 456), (1385, false, 456), (1388, false, 228), (1390, false, 228), (1396, false, 456), (1397, false, 456), (1398, false, 228), (1400, false, 456), (1401, false, 456), (1412, false, 456), (1413, false, 228), (1414, false, 456), (1416, false, 228), (1417, false, 228), (1420, false, 228), (1422, false, 228), (1444, false, 456), (1446, false, 456), (1448, false, 456), (1452, false, 228), (1454, false, 228), (1460, false, 456), (1462, false, 228), (1464, false, 456), (1508, false, 228), (1509, false, 228), (1510, false, 228), (1512, false, 228), (1513, false, 228), (1524, false, 228), (1525, false, 228), (1528, false, 228), (1529, false, 228), (1540, false, 228), (1542, false, 228), (1572, false, 228), (1574, false, 228), (1576, false, 228), (1588, false, 228), (1592, false, 228)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(310, (1 : Int))], some (1 : Int), none⟩, ⟨[(312, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse3)
    (cert := [(6, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (59, false, 1), (64, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
