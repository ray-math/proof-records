import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse0)
    (cert := [(0, true, 14), (1, true, 4), (2, true, 12), (3, true, 2), (4, true, 6), (5, true, 6), (6, true, 10), (7, true, 6), (8, true, 6), (9, true, 16), (10, true, 6), (11, true, 6), (12, true, 6), (13, true, 2), (17, true, 2), (18, true, 6), (19, true, 62), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 1), (25, true, 8), (26, true, 2), (27, true, 8), (28, true, 6), (29, true, 6), (30, true, 8), (31, true, 48), (32, true, 6), (33, true, 3), (34, true, 12), (35, true, 7), (36, true, 6), (37, true, 7), (38, true, 8), (39, true, 7), (40, true, 32), (41, true, 16), (42, true, 6), (43, true, 6), (44, true, 16), (45, true, 6), (46, true, 6), (47, true, 5), (48, true, 11), (49, true, 16), (50, true, 16), (51, true, 6), (52, true, 11), (53, true, 11), (54, true, 2), (55, true, 1), (56, true, 12), (57, true, 12), (58, true, 2), (59, true, 2), (60, true, 1), (61, true, 2), (62, true, 2), (63, true, 2), (64, true, 1), (65, true, 2), (66, true, 6), (67, true, 2), (68, true, 20), (69, true, 4), (70, true, 14), (71, true, 14), (72, true, 20), (73, true, 6), (74, true, 13), (75, true, 1), (76, true, 2), (77, true, 1), (78, true, 2), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 2), (84, true, 1), (85, true, 2), (86, true, 2), (87, true, 1), (88, true, 2), (89, true, 2), (90, true, 2), (91, true, 1), (92, true, 2), (93, true, 6), (94, true, 6), (95, true, 1), (96, true, 5), (97, true, 2), (98, true, 6), (101, false, 6), (102, false, 6), (103, false, 48), (104, false, 1), (105, false, 8), (106, false, 2), (107, false, 62), (108, false, 32), (110, false, 6), (111, false, 6)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1158, false, 7), (1190, false, 7), (1222, false, 7), (1254, false, 7), (1262, false, 7), (1270, false, 7), (1286, false, 4), (1318, false, 4), (1350, false, 4), (1380, false, 7), (1381, false, 7), (1382, false, 1), (1384, false, 7), (1385, false, 1), (1388, false, 7), (1390, false, 1), (1396, false, 7), (1398, false, 1), (1400, false, 6), (1412, false, 7), (1413, false, 7), (1414, false, 1), (1416, false, 1), (1417, false, 1), (1444, false, 7), (1445, false, 7), (1446, false, 1), (1448, false, 1), (1449, false, 1), (1476, false, 7), (1477, false, 7), (1478, false, 1), (1480, false, 1), (1508, false, 7), (1509, false, 4), (1510, false, 1), (1512, false, 4), (1516, false, 7), (1518, false, 1), (1524, false, 7), (1526, false, 1), (1528, false, 4), (1540, false, 4), (1541, false, 4), (1572, false, 4), (1573, false, 4), (1604, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], some (1 : Int), none⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩, ⟨[(261, (1 : Int))], some (1 : Int), none⟩, ⟨[(265, (1 : Int))], some (1 : Int), none⟩, ⟨[(269, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse0)
    (cert := [(14, true, 1), (15, true, 1), (16, true, 1), (68, true, 1), (109, false, 1), (111, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
