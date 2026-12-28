import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse6)
    (cert := [(0, true, 236), (1, true, 84), (2, true, 156), (4, true, 142), (6, true, 180), (8, true, 156), (9, true, 2), (10, true, 78), (11, true, 78), (12, true, 158), (14, true, 78), (15, true, 24), (16, true, 80), (17, true, 180), (20, true, 24), (21, true, 156), (22, true, 234), (23, true, 336), (24, true, 104), (25, true, 40), (26, true, 104), (27, true, 24), (28, true, 24), (29, true, 104), (30, true, 40), (31, true, 104), (32, true, 24), (33, true, 52), (34, true, 52), (35, true, 318), (36, true, 78), (38, true, 94), (39, true, 142), (40, true, 78), (41, true, 118), (42, true, 118), (43, true, 158), (44, true, 40), (45, true, 64), (46, true, 158), (48, true, 40), (49, true, 64), (50, true, 158), (52, true, 76), (53, true, 76), (54, true, 6), (55, true, 140), (56, true, 6), (57, true, 12), (58, true, 78), (59, true, 58), (60, true, 36), (61, true, 142), (62, true, 130), (63, true, 26), (64, true, 156), (65, true, 16), (66, true, 40), (67, true, 40), (68, true, 40), (69, true, 40), (70, true, 78), (71, true, 1), (72, true, 260), (73, true, 102), (74, true, 416), (75, true, 236), (76, true, 260), (77, true, 128), (78, true, 40), (79, true, 40), (80, true, 40), (81, true, 64), (82, true, 40), (83, true, 64), (84, true, 16), (85, true, 40), (86, true, 40), (87, true, 40), (88, true, 40), (89, true, 64), (90, true, 64), (91, true, 40), (92, true, 40), (93, true, 24), (94, false, 318), (96, false, 204), (97, true, 726)])
    (bcert := [(1126, false, 64), (1134, false, 64), (1142, false, 64), (1158, false, 64), (1166, false, 24), (1190, false, 64), (1198, false, 24), (1222, false, 64), (1230, false, 24), (1254, false, 64), (1262, false, 64), (1270, false, 64), (1286, false, 24), (1294, false, 24), (1318, false, 24), (1326, false, 24), (1350, false, 24), (1380, false, 64), (1381, false, 64), (1384, false, 64), (1385, false, 40), (1388, false, 64), (1389, false, 24), (1396, false, 64), (1400, false, 24), (1412, false, 64), (1413, false, 64), (1416, false, 40), (1417, false, 40), (1420, false, 24), (1421, false, 24), (1444, false, 64), (1445, false, 64), (1448, false, 40), (1449, false, 40), (1452, false, 24), (1453, false, 24), (1476, false, 64), (1477, false, 64), (1480, false, 40), (1484, false, 24), (1508, false, 64), (1509, false, 24), (1512, false, 24), (1516, false, 64), (1517, false, 24), (1524, false, 64), (1540, false, 24), (1541, false, 24), (1548, false, 24), (1572, false, 24), (1573, false, 24), (1580, false, 24), (1604, false, 24)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(264, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse6)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 1), (11, true, 1), (13, true, 2), (14, true, 1), (18, true, 2), (19, true, 2), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (47, true, 2), (51, true, 2), (53, true, 2), (57, true, 2), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (63, true, 2), (64, true, 2), (70, true, 1), (72, true, 2), (75, true, 2), (96, true, 4)])
    (bcert := [(374, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
