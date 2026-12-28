import ProofLab.Erdos1011N41S9A5L7R63J21T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l7_R63J21t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 63 21 2 ++ [],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 7 5 55 16 0 63 21 2 ++ [],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l7_R63J21t2_sparse0)
    (cert := [(0, true, 29), (1, true, 12), (2, true, 12), (3, true, 18), (4, true, 6), (5, true, 29), (6, true, 12), (7, true, 29), (8, true, 12), (9, true, 8), (10, true, 20), (11, true, 16), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 4), (16, true, 12), (17, true, 16), (18, true, 16), (19, true, 12), (20, true, 12), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 12), (25, true, 7), (26, true, 7), (27, true, 23), (28, true, 5), (29, true, 6), (30, true, 12), (31, true, 23), (32, true, 13), (33, true, 6), (34, true, 8), (35, true, 12), (36, true, 12), (37, true, 16), (38, true, 17), (39, true, 12), (40, true, 29), (41, true, 6), (42, true, 17), (43, true, 6), (44, true, 6), (45, true, 6), (46, true, 11)])
    (bcert := [(1188, false, 12), (1190, false, 12), (1192, false, 12), (1196, false, 12), (1198, false, 12), (1204, false, 12), (1206, false, 6), (1208, false, 12), (1252, false, 23), (1253, false, 23), (1254, false, 23), (1256, false, 23), (1257, false, 23), (1260, false, 23), (1261, false, 6), (1262, false, 23), (1268, false, 23), (1269, false, 23), (1270, false, 17), (1272, false, 23), (1273, false, 23), (1284, false, 23), (1285, false, 6), (1286, false, 23), (1288, false, 6), (1289, false, 6), (1292, false, 23), (1293, false, 6), (1294, false, 23), (1316, false, 6), (1318, false, 6), (1320, false, 6), (1324, false, 6), (1326, false, 6), (1332, false, 6), (1336, false, 6), (1380, false, 23), (1381, false, 23), (1382, false, 23), (1384, false, 23), (1385, false, 23), (1388, false, 23), (1389, false, 6), (1390, false, 23), (1396, false, 23), (1397, false, 23), (1398, false, 17), (1400, false, 23), (1401, false, 23), (1412, false, 23), (1413, false, 6), (1414, false, 23), (1416, false, 6), (1417, false, 6), (1420, false, 23), (1421, false, 6), (1422, false, 23), (1444, false, 6), (1446, false, 6), (1448, false, 6), (1452, false, 6), (1454, false, 6), (1460, false, 6), (1464, false, 6), (1508, false, 17), (1509, false, 17), (1510, false, 17), (1512, false, 17), (1513, false, 17), (1516, false, 17), (1518, false, 17), (1524, false, 17), (1525, false, 17), (1526, false, 11), (1528, false, 17), (1529, false, 17), (1540, false, 17), (1542, false, 17), (1548, false, 17), (1550, false, 17)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l7_R63J21t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
