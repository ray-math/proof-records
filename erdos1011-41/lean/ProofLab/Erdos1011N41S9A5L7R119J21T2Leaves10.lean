import ProofLab.Erdos1011N41S9A5L7R119J21T2Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R119J21t2_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 119 21 2 ++ [⟨[(296, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R119J21t2_sparse10)
    (cert := [(0, true, 1166), (1, true, 1166), (2, true, 360), (3, true, 583), (4, true, 223), (5, true, 1166), (6, true, 1166), (7, true, 806), (8, true, 80), (9, true, 360), (10, true, 137), (11, true, 443), (12, true, 121), (13, true, 443), (14, true, 51), (15, true, 86), (16, true, 806), (17, true, 806), (18, true, 200), (19, true, 243), (20, true, 806), (21, true, 1166), (22, true, 806), (23, true, 806), (24, true, 137), (25, true, 443), (26, true, 121), (27, true, 443), (28, true, 137), (29, true, 443), (30, true, 363), (31, true, 80), (32, true, 121), (33, true, 481), (34, true, 363), (35, true, 363), (36, true, 603), (37, true, 121), (38, true, 223), (39, true, 121), (40, true, 564), (41, true, 443), (42, true, 443), (43, true, 223), (44, true, 223), (45, true, 223), (46, true, 563), (47, true, 363), (48, true, 363), (49, true, 40), (50, true, 360), (51, true, 443), (52, true, 606), (53, true, 723), (54, true, 223), (55, true, 121), (56, true, 322), (57, true, 1166), (58, true, 806), (59, true, 583), (60, true, 137), (61, true, 137), (62, true, 137), (63, true, 137), (64, true, 360), (65, true, 223), (66, true, 223), (67, true, 223), (68, true, 223), (69, true, 360), (70, true, 223), (71, true, 137), (72, true, 223), (73, true, 223), (74, true, 360), (75, true, 1612), (76, true, 1972), (77, true, 806), (78, true, 806)])
    (bcert := [(1132, false, 446), (1133, false, 446), (1134, false, 446), (1164, false, 446), (1165, false, 446), (1166, false, 446), (1196, false, 446), (1198, false, 446), (1252, false, 360), (1253, false, 360), (1254, false, 360), (1256, false, 360), (1257, false, 360), (1260, false, 223), (1262, false, 223), (1268, false, 360), (1269, false, 360), (1272, false, 360), (1273, false, 360), (1284, false, 360), (1286, false, 360), (1292, false, 223), (1294, false, 223), (1316, false, 360), (1318, false, 360), (1320, false, 360), (1324, false, 223), (1326, false, 223), (1332, false, 360), (1336, false, 360), (1380, false, 360), (1381, false, 360), (1382, false, 360), (1384, false, 360), (1385, false, 360), (1388, false, 223), (1390, false, 223), (1396, false, 360), (1397, false, 360), (1400, false, 360), (1401, false, 360), (1412, false, 360), (1414, false, 360), (1420, false, 223), (1422, false, 223), (1444, false, 360), (1446, false, 360), (1448, false, 360), (1452, false, 223), (1454, false, 223), (1460, false, 360), (1464, false, 360), (1508, false, 137), (1509, false, 137), (1510, false, 137), (1512, false, 137), (1513, false, 137), (1524, false, 137), (1525, false, 137), (1528, false, 137), (1529, false, 137), (1540, false, 137), (1542, false, 137), (1572, false, 137), (1574, false, 137), (1576, false, 137), (1588, false, 137), (1592, false, 137)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R119J21t2_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
