import ProofLab.Erdos1011N41S9A6L5EdgeR127J101T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse9)
    (cert := [(0, true, 60), (2, true, 54), (3, true, 66), (5, true, 66), (6, true, 156), (7, true, 54), (8, true, 72), (9, true, 264), (10, true, 264), (11, true, 60), (12, true, 60), (13, true, 273), (14, true, 6), (15, true, 12), (16, true, 6), (17, true, 12), (18, true, 6), (19, true, 12), (20, true, 27), (21, true, 27), (22, true, 27), (23, true, 6), (24, true, 6), (25, true, 10), (27, true, 6), (28, true, 60), (29, true, 27), (31, true, 44), (32, true, 27), (33, true, 135), (34, true, 27), (35, true, 60), (37, true, 135), (38, true, 6), (39, true, 6), (40, true, 10), (41, true, 6), (42, true, 39), (43, true, 39), (44, true, 3), (45, true, 81), (46, true, 54), (47, true, 81), (49, true, 54), (50, true, 10), (52, true, 102), (53, true, 102), (55, true, 6), (56, true, 10), (58, true, 6), (59, true, 10), (60, true, 10), (62, true, 40), (63, true, 24), (65, true, 6), (66, true, 10), (67, true, 17), (69, true, 72), (70, true, 72), (71, true, 60), (72, true, 60), (73, true, 6), (74, true, 6), (75, true, 6), (76, true, 6), (77, true, 6), (78, true, 6), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (86, true, 135), (87, true, 60), (88, true, 195), (89, false, 102), (90, false, 102), (91, true, 44)])
    (bcert := [(1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 6), (1380, false, 6), (1381, false, 6), (1382, false, 6), (1384, false, 6), (1388, false, 6), (1390, false, 6), (1396, false, 6), (1400, false, 6), (1412, false, 6), (1413, false, 6), (1414, false, 6), (1444, false, 6), (1445, false, 6), (1446, false, 6), (1476, false, 6), (1477, false, 6), (1478, false, 6), (1508, false, 6), (1509, false, 6), (1510, false, 6), (1512, false, 6), (1516, false, 6), (1518, false, 6), (1524, false, 6), (1528, false, 6), (1540, false, 6), (1541, false, 6), (1542, false, 6), (1572, false, 6), (1573, false, 6), (1574, false, 6), (1604, false, 6), (1605, false, 6), (1606, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a6l5edge_R127J101t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 6 55 13 1 127 101 2 ++ [⟨[(366, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(524, (1 : Int))], some (1 : Int), none⟩, ⟨[(532, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse9)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (26, true, 2), (28, true, 2), (30, true, 10), (33, true, 2), (35, true, 2), (36, true, 2), (40, true, 2), (42, true, 2), (45, true, 2), (48, true, 2), (51, true, 2), (54, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (64, true, 4), (68, true, 1), (70, true, 2), (71, true, 2), (86, true, 2), (87, true, 2), (88, true, 4), (90, true, 2), (91, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a6l5edge_R127J101t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
