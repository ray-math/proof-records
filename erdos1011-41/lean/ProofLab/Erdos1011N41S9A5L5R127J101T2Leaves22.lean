import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse22

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf44 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse22)
    (cert := [(0, true, 46), (1, true, 30), (2, true, 10), (5, true, 40), (6, true, 30), (7, true, 30), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 10), (12, true, 12), (13, true, 10), (14, true, 10), (15, true, 12), (16, true, 12), (17, true, 12), (18, true, 36), (19, true, 36), (20, true, 36), (21, true, 6), (22, true, 210), (24, true, 40), (25, true, 50), (26, true, 40), (27, true, 12), (29, true, 12), (31, true, 12), (33, true, 12), (34, true, 42), (37, true, 50), (38, true, 30), (40, true, 12), (41, true, 30), (42, true, 20), (43, true, 40), (44, true, 10), (45, true, 40), (47, true, 12), (48, true, 12), (50, true, 42), (52, true, 12), (53, true, 12), (55, true, 42), (56, true, 6), (57, true, 6), (59, true, 42), (60, true, 30), (61, true, 12), (63, true, 6), (64, true, 9), (65, true, 44), (66, true, 56), (67, true, 46), (68, true, 46), (69, true, 56), (70, true, 30), (71, true, 10), (72, true, 10), (73, true, 10), (75, true, 50), (76, true, 70), (77, true, 10), (78, true, 130), (79, false, 48), (80, true, 96), (83, false, 210)])
    (bcert := [(1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1286, false, 10), (1316, false, 10), (1317, false, 10), (1318, false, 10), (1348, false, 10), (1349, false, 10), (1350, false, 10), (1380, false, 10), (1381, false, 10), (1382, false, 10), (1384, false, 10), (1388, false, 10), (1390, false, 10), (1396, false, 10), (1398, false, 10), (1400, false, 10), (1412, false, 10), (1413, false, 10), (1414, false, 10), (1444, false, 10), (1445, false, 10), (1446, false, 10), (1476, false, 10), (1477, false, 10), (1478, false, 10), (1508, false, 10), (1509, false, 10), (1510, false, 10), (1512, false, 10), (1516, false, 10), (1518, false, 10), (1524, false, 10), (1526, false, 10), (1528, false, 10), (1540, false, 10), (1541, false, 10), (1542, false, 10), (1572, false, 10), (1573, false, 10), (1574, false, 10), (1604, false, 10), (1605, false, 10), (1606, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf45 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse22)
    (cert := [(0, true, 72), (1, true, 18), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (12, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 72), (19, true, 72), (20, true, 72), (21, true, 54), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (28, true, 2), (30, true, 2), (32, true, 2), (33, true, 2), (35, true, 12), (36, true, 8), (37, true, 18), (38, true, 18), (39, true, 2), (41, true, 18), (43, true, 18), (45, true, 18), (46, true, 2), (48, true, 2), (49, true, 20), (51, true, 2), (53, true, 2), (54, true, 20), (57, true, 2), (58, true, 20), (60, true, 18), (62, true, 2), (63, true, 1), (64, true, 8), (65, true, 70), (66, true, 72), (67, true, 54), (68, true, 54), (69, true, 72), (70, true, 18), (75, true, 18), (76, true, 18), (78, true, 54), (79, false, 74), (80, true, 214), (83, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse22_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
