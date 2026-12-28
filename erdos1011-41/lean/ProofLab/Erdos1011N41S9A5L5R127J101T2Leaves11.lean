import ProofLab.Erdos1011N41S9A5L5R127J101T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse11)
    (cert := [(0, true, 170), (1, true, 102), (2, true, 68), (3, true, 102), (4, true, 102), (5, true, 102), (6, true, 68), (7, true, 68), (8, true, 6), (9, true, 34), (10, true, 34), (11, true, 51), (12, true, 51), (13, true, 51), (14, true, 68), (15, true, 6), (16, true, 68), (17, true, 68), (18, true, 68), (19, true, 6), (20, true, 68), (21, true, 68), (22, true, 68), (27, true, 68), (28, true, 68), (29, true, 68), (30, true, 102), (31, true, 51), (32, true, 102), (33, true, 51), (34, true, 51), (35, true, 102), (36, true, 68), (37, true, 1326), (38, true, 6), (39, true, 6), (40, true, 6), (41, true, 6), (42, true, 78), (43, true, 30), (44, true, 1445), (45, true, 119), (46, true, 34), (47, true, 6), (48, true, 34), (49, true, 119), (50, true, 17), (51, true, 85), (52, true, 1275), (53, true, 102), (54, true, 68), (55, true, 6), (56, true, 6), (57, true, 102), (58, true, 6), (59, true, 68), (60, true, 68), (61, true, 68), (62, true, 6), (63, true, 6), (64, true, 96), (65, true, 12), (66, true, 68), (67, true, 68), (68, true, 68), (69, true, 6), (70, true, 90), (71, true, 18), (72, true, 72), (73, true, 36), (74, true, 68), (75, true, 6), (76, true, 45), (77, true, 164), (78, true, 170), (79, true, 170), (80, true, 170), (81, true, 170), (82, true, 102), (83, true, 68), (84, true, 68), (85, true, 68), (86, true, 68), (87, true, 68), (88, true, 68), (89, true, 68), (90, true, 68), (91, true, 68), (92, true, 68), (93, true, 68), (94, true, 68), (95, true, 68), (96, true, 68), (97, true, 68), (98, true, 68), (99, true, 68), (100, true, 68), (101, true, 68), (102, true, 68), (103, true, 68), (105, true, 1445), (107, false, 1428), (108, true, 1496), (109, false, 6), (110, false, 6), (111, false, 108), (112, true, 102), (113, true, 102)])
    (bcert := [(1380, false, 68), (1381, false, 68), (1382, false, 68), (1384, false, 68), (1385, false, 68), (1388, false, 68), (1389, false, 68), (1390, false, 68), (1396, false, 68), (1398, false, 68), (1412, false, 68), (1413, false, 68), (1414, false, 68), (1416, false, 68), (1417, false, 68), (1420, false, 68), (1421, false, 68), (1422, false, 68), (1444, false, 68), (1445, false, 68), (1446, false, 68), (1448, false, 68), (1449, false, 68), (1452, false, 68), (1453, false, 68), (1454, false, 68), (1476, false, 68), (1477, false, 68), (1478, false, 68), (1480, false, 68), (1481, false, 68), (1484, false, 68), (1485, false, 68), (1486, false, 68)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R127J101t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 127 101 2 ++ [⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(484, (1 : Int))], none, some (0 : Int)⟩, ⟨[(494, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R127J101t2_sparse11)
    (cert := [(23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (110, false, 1), (111, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R127J101t2_sparse11_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
