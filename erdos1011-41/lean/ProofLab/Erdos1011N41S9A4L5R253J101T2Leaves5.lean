import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(270, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse5)
    (cert := [(15, true, 1), (17, true, 1), (18, true, 1), (19, true, 1), (73, false, 1), (77, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse5)
    (cert := [(0, true, 6), (1, true, 12), (2, true, 2), (3, true, 9), (4, true, 20), (5, true, 20), (6, true, 20), (7, true, 6), (8, true, 13), (9, true, 13), (10, true, 22), (11, true, 4), (12, true, 13), (13, true, 6), (14, true, 8), (16, true, 6), (20, true, 8), (21, true, 4), (22, true, 4), (23, true, 6), (24, true, 6), (25, true, 8), (26, true, 8), (27, true, 6), (28, true, 8), (29, true, 58), (30, true, 20), (31, true, 13), (32, true, 6), (33, true, 18), (34, true, 15), (35, true, 13), (36, true, 13), (37, true, 13), (38, true, 13), (39, true, 26), (40, true, 6), (41, true, 8), (42, true, 26), (43, true, 6), (44, true, 8), (45, true, 26), (46, true, 20), (47, true, 6), (48, true, 6), (49, true, 20), (50, true, 13), (51, true, 15), (52, true, 3), (53, true, 21), (54, true, 26), (55, true, 26), (56, true, 13), (57, true, 34), (58, true, 34), (59, true, 34), (60, true, 30), (61, true, 34), (62, true, 20), (63, true, 16), (64, true, 6), (65, true, 8), (66, true, 6), (67, true, 8), (68, true, 8), (69, true, 8), (70, true, 8), (71, true, 6), (72, false, 58), (75, false, 6), (76, true, 20)])
    (bcert := [(1126, false, 8), (1134, false, 8), (1142, false, 8), (1158, false, 8), (1166, false, 2), (1190, false, 8), (1198, false, 2), (1222, false, 8), (1230, false, 2), (1254, false, 8), (1262, false, 8), (1270, false, 8), (1286, false, 8), (1294, false, 2), (1318, false, 8), (1326, false, 2), (1350, false, 8), (1380, false, 8), (1381, false, 8), (1384, false, 8), (1385, false, 8), (1388, false, 8), (1389, false, 2), (1396, false, 8), (1412, false, 8), (1413, false, 8), (1416, false, 8), (1417, false, 8), (1420, false, 2), (1421, false, 2), (1444, false, 8), (1445, false, 8), (1448, false, 8), (1449, false, 8), (1452, false, 2), (1453, false, 2), (1476, false, 8), (1477, false, 8), (1480, false, 8), (1484, false, 2), (1508, false, 8), (1509, false, 8), (1512, false, 8), (1513, false, 8), (1516, false, 8), (1517, false, 2), (1524, false, 8), (1540, false, 8), (1541, false, 8), (1544, false, 8), (1548, false, 2), (1572, false, 8), (1573, false, 8), (1576, false, 8), (1580, false, 2), (1604, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
