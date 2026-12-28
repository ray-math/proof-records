import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse13)
    (cert := [(0, true, 1), (2, true, 2), (3, true, 1), (8, true, 2), (11, true, 2), (16, true, 2), (20, true, 1), (23, true, 1), (24, true, 1), (27, true, 14), (32, true, 1), (34, true, 1), (38, true, 1), (39, true, 2), (45, true, 1), (46, true, 15), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 15), (54, true, 1), (58, true, 1), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 2), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (78, true, 1), (79, true, 1), (81, true, 1), (83, true, 2), (84, true, 18), (85, true, 16), (86, false, 14)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1316, false, 1), (1317, false, 1), (1348, false, 1), (1349, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1444, false, 1), (1445, false, 1), (1476, false, 1), (1477, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1512, false, 1), (1516, false, 1), (1518, false, 1), (1524, false, 1), (1526, false, 1), (1528, false, 1), (1540, false, 1), (1541, false, 1), (1572, false, 1), (1573, false, 1), (1604, false, 1), (1605, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse13)
    (cert := [(0, true, 3), (1, true, 3), (2, true, 1), (3, true, 4), (4, true, 3), (5, true, 3), (6, true, 3), (7, true, 1), (9, true, 1), (10, true, 1), (12, true, 1), (13, true, 1), (14, true, 5), (15, true, 1), (17, true, 1), (18, true, 3), (19, true, 3), (21, true, 3), (22, true, 3), (25, true, 45), (26, true, 63), (28, true, 4), (29, true, 4), (30, true, 2), (31, true, 6), (33, true, 6), (35, true, 6), (36, true, 6), (37, true, 12), (39, true, 5), (40, true, 5), (41, true, 1), (42, true, 6), (43, true, 2), (44, true, 4), (47, true, 2), (49, true, 4), (50, true, 2), (51, true, 6), (52, true, 6), (53, true, 12), (55, true, 6), (56, true, 6), (57, true, 12), (59, true, 3), (60, true, 3), (61, true, 12), (62, true, 12), (63, true, 3), (65, true, 5), (66, true, 4), (67, true, 4), (68, true, 5), (69, true, 3), (70, true, 1), (80, true, 1), (81, true, 1), (83, true, 5), (84, true, 2), (86, true, 10), (87, false, 12), (88, false, 6), (89, false, 6), (90, false, 45), (91, false, 63)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1), (1380, false, 1), (1381, false, 1), (1382, false, 1), (1384, false, 1), (1388, false, 1), (1390, false, 1), (1396, false, 1), (1398, false, 1), (1400, false, 1), (1412, false, 1), (1413, false, 1), (1414, false, 1), (1444, false, 1), (1445, false, 1), (1446, false, 1), (1476, false, 1), (1477, false, 1), (1478, false, 1), (1508, false, 1), (1509, false, 1), (1510, false, 1), (1512, false, 1), (1516, false, 1), (1518, false, 1), (1524, false, 1), (1526, false, 1), (1528, false, 1), (1540, false, 1), (1541, false, 1), (1542, false, 1), (1572, false, 1), (1573, false, 1), (1574, false, 1), (1604, false, 1), (1605, false, 1), (1606, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
