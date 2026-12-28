import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse11)
    (cert := [(0, true, 12), (1, true, 10), (2, true, 12), (3, true, 10), (4, true, 10), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 62), (12, true, 2), (15, true, 2), (19, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 10), (28, true, 2), (29, true, 12), (30, true, 12), (31, true, 10), (32, true, 50), (34, true, 2), (35, true, 10), (36, true, 10), (37, true, 10), (38, true, 2), (39, true, 2), (40, true, 10), (41, true, 2), (42, true, 50), (45, true, 10), (46, true, 10), (47, true, 2), (48, true, 10), (49, true, 10), (50, true, 2), (51, true, 12), (52, true, 2), (53, true, 10), (54, true, 2), (55, true, 10), (56, true, 10), (57, true, 20), (59, true, 2), (60, true, 5), (63, true, 10), (64, true, 10), (66, true, 10), (67, true, 2), (72, true, 10), (73, true, 50), (74, true, 20), (76, true, 14), (79, true, 24), (80, true, 10), (81, false, 50)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩, ⟨[(485, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse11)
    (cert := [(0, true, 38), (2, true, 38), (4, true, 28), (5, true, 48), (6, true, 48), (7, true, 38), (8, true, 48), (9, true, 38), (10, true, 38), (11, true, 8), (12, true, 2), (13, true, 10), (14, true, 10), (15, true, 10), (16, true, 2), (17, true, 8), (18, true, 10), (19, true, 10), (20, true, 4), (21, true, 6), (22, true, 8), (23, true, 2), (29, true, 28), (30, true, 28), (31, true, 28), (33, true, 10), (35, true, 28), (36, true, 28), (37, true, 28), (43, true, 38), (44, true, 38), (45, true, 18), (46, true, 18), (48, true, 18), (51, true, 28), (58, true, 18), (61, true, 9), (62, true, 38), (63, true, 38), (64, true, 28), (65, true, 28), (66, true, 18), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 10), (72, true, 28), (74, true, 56), (76, true, 28), (77, true, 10), (79, true, 56), (80, true, 28), (81, true, 76)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1268, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1288, false, 10), (1289, false, 10), (1292, false, 10), (1300, false, 10), (1304, false, 10), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1320, false, 10), (1321, false, 10), (1324, false, 10), (1332, false, 10), (1336, false, 10), (1348, false, 10), (1349, false, 10), (1350, false, 10), (1352, false, 10), (1353, false, 10), (1356, false, 10), (1364, false, 10), (1368, false, 10), (1380, false, 10), (1381, false, 10), (1382, false, 10), (1384, false, 10), (1385, false, 10), (1388, false, 10), (1389, false, 10), (1396, false, 10), (1412, false, 10), (1414, false, 10), (1420, false, 10), (1428, false, 10), (1444, false, 10), (1446, false, 10), (1452, false, 10), (1460, false, 10), (1476, false, 10), (1478, false, 10), (1484, false, 10), (1492, false, 10), (1508, false, 10), (1510, false, 10), (1516, false, 10), (1524, false, 10), (1540, false, 10), (1542, false, 10), (1548, false, 10), (1556, false, 10), (1572, false, 10), (1574, false, 10), (1580, false, 10), (1588, false, 10), (1604, false, 10), (1606, false, 10), (1612, false, 10), (1620, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
