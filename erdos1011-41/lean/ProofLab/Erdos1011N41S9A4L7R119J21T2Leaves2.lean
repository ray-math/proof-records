import ProofLab.Erdos1011N41S9A4L7R119J21T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l7_R119J21t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 4 55 17 0 119 21 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l7_R119J21t2_sparse2)
    (cert := [(0, true, 5), (1, true, 3), (2, true, 3), (3, true, 6), (4, true, 1), (5, true, 3), (6, true, 6), (7, true, 4), (8, true, 6), (9, true, 5), (10, true, 1), (11, true, 1), (12, true, 2), (13, true, 3), (14, true, 6), (15, true, 6), (16, true, 2), (17, true, 5), (18, true, 3), (19, true, 2), (20, true, 6), (21, true, 3), (22, true, 2), (23, true, 2), (24, true, 2), (25, true, 3), (26, true, 4), (27, true, 4), (28, true, 2), (29, true, 1), (30, true, 2), (31, true, 1), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 4), (36, true, 2), (37, true, 2), (38, true, 4), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 2), (43, true, 4), (44, true, 2), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 5), (52, true, 3), (53, true, 6), (54, true, 10)])
    (bcert := [(1132, false, 1), (1133, false, 1), (1134, false, 1), (1164, false, 1), (1165, false, 1), (1166, false, 1), (1196, false, 1), (1198, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1288, false, 1), (1316, false, 1), (1318, false, 1), (1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1385, false, 2), (1388, false, 1), (1390, false, 1), (1396, false, 2), (1397, false, 2), (1398, false, 2), (1400, false, 2), (1401, false, 2), (1412, false, 2), (1413, false, 1), (1414, false, 2), (1416, false, 2), (1417, false, 1), (1420, false, 1), (1422, false, 1), (1444, false, 2), (1446, false, 1), (1448, false, 2), (1460, false, 2), (1462, false, 1), (1464, false, 2), (1508, false, 1), (1510, false, 1), (1512, false, 1), (1524, false, 1), (1526, false, 1), (1528, false, 1), (1540, false, 1), (1542, false, 1), (1544, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l7_R119J21t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
