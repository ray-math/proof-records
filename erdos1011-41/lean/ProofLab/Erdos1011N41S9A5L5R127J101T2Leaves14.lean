import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse14)
    (cert := [(1, true, 6), (2, true, 4), (5, true, 2), (6, true, 6), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 4), (15, true, 6), (16, true, 4), (20, true, 4), (21, true, 6), (22, true, 6), (23, true, 2), (24, true, 2), (25, true, 114), (26, true, 6), (27, true, 6), (28, true, 2), (29, true, 2), (30, true, 64), (32, true, 10), (33, true, 10), (34, true, 10), (35, true, 10), (37, true, 20), (38, true, 6), (39, true, 6), (40, true, 4), (41, true, 10), (42, true, 4), (43, true, 6), (45, true, 2), (47, true, 6), (48, true, 4), (49, true, 10), (51, true, 10), (52, true, 20), (53, true, 10), (55, true, 4), (56, true, 6), (57, true, 20), (58, true, 10), (62, true, 20), (64, true, 20), (66, true, 5), (68, true, 2), (69, true, 6), (72, true, 6), (73, true, 6), (78, true, 6), (79, true, 2), (81, true, 10), (82, false, 20), (83, false, 10), (84, false, 10), (85, false, 114), (86, true, 6), (87, false, 64)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse14)
    (cert := [(0, true, 14), (3, true, 42), (4, true, 56), (7, true, 56), (8, true, 42), (9, true, 42), (11, true, 14), (12, true, 14), (13, true, 14), (14, true, 14), (16, true, 24), (17, true, 14), (18, true, 14), (19, true, 18), (20, true, 6), (22, true, 24), (25, true, 366), (26, true, 42), (27, true, 56), (28, true, 70), (29, true, 56), (31, true, 42), (32, true, 24), (33, true, 24), (34, true, 24), (36, true, 24), (37, true, 66), (38, true, 70), (39, true, 42), (41, true, 24), (43, true, 42), (44, true, 28), (45, true, 56), (46, true, 14), (47, true, 56), (49, true, 24), (50, true, 24), (52, true, 66), (53, true, 24), (54, true, 12), (55, true, 12), (57, true, 66), (59, true, 6), (60, true, 18), (61, true, 66), (63, true, 42), (65, true, 24), (66, true, 3), (67, true, 18), (68, true, 70), (69, true, 70), (70, true, 32), (71, true, 56), (72, true, 70), (73, true, 42), (74, true, 14), (75, true, 14), (76, true, 14), (78, true, 70), (79, true, 98), (80, true, 14), (81, true, 182), (82, false, 66), (83, false, 24), (84, false, 24), (85, false, 366), (86, true, 42), (87, true, 42)])
    (bcert := [(1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1260, false, 14), (1262, false, 14), (1268, false, 14), (1270, false, 14), (1272, false, 14), (1284, false, 14), (1285, false, 14), (1286, false, 14), (1316, false, 14), (1317, false, 14), (1318, false, 14), (1348, false, 14), (1349, false, 14), (1350, false, 14), (1380, false, 14), (1381, false, 14), (1382, false, 14), (1384, false, 14), (1388, false, 14), (1390, false, 14), (1396, false, 14), (1398, false, 14), (1400, false, 14), (1412, false, 14), (1413, false, 14), (1414, false, 14), (1444, false, 14), (1445, false, 14), (1446, false, 14), (1476, false, 14), (1477, false, 14), (1478, false, 14), (1508, false, 14), (1509, false, 14), (1510, false, 14), (1512, false, 14), (1516, false, 14), (1518, false, 14), (1524, false, 14), (1526, false, 14), (1528, false, 14), (1540, false, 14), (1541, false, 14), (1542, false, 14), (1572, false, 14), (1573, false, 14), (1574, false, 14), (1604, false, 14), (1605, false, 14), (1606, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
