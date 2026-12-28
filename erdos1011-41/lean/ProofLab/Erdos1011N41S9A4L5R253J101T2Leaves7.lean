import ProofLab.Erdos1011N41S9A4L5R253J101T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse7)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 2), (3, true, 1), (4, true, 2), (5, true, 1), (6, true, 2), (7, true, 2), (11, true, 1), (12, true, 1), (15, true, 1), (16, true, 1), (19, true, 1), (23, true, 2), (24, true, 2), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 2), (55, true, 2), (60, true, 2), (63, true, 2), (66, true, 2), (67, true, 1), (68, true, 1), (69, true, 1), (72, true, 2), (74, true, 2), (79, true, 1), (80, true, 2), (81, true, 1), (82, true, 1), (83, true, 2), (105, true, 4)])
    (bcert := [(486, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R253J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 253 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R253J101t2_sparse7)
    (cert := [(0, true, 1481), (4, true, 1312), (6, true, 901), (7, true, 901), (8, true, 411), (9, true, 411), (10, true, 933), (11, true, 1019), (12, true, 1019), (13, true, 207), (14, true, 207), (15, true, 1481), (17, true, 557), (18, true, 207), (19, true, 1019), (20, true, 207), (21, true, 376), (22, true, 207), (25, true, 207), (26, true, 207), (27, true, 288), (28, true, 88), (29, true, 172), (30, true, 146), (31, true, 230), (32, true, 207), (33, true, 207), (34, true, 207), (35, true, 58), (36, true, 318), (37, true, 172), (38, true, 376), (39, true, 207), (40, true, 376), (41, true, 1105), (42, true, 5044), (43, true, 1019), (44, true, 465), (45, true, 1688), (46, true, 465), (47, true, 1019), (48, true, 290), (50, true, 2767), (51, true, 2038), (52, true, 35), (53, true, 204), (54, true, 172), (56, true, 2038), (57, true, 35), (58, true, 204), (59, true, 172), (60, true, 1105), (61, true, 933), (62, true, 933), (63, true, 933), (64, true, 172), (65, true, 2038), (67, true, 1019), (68, true, 115), (69, true, 2942), (70, true, 35), (71, true, 350), (72, true, 1688), (73, true, 2477), (74, true, 2038), (75, true, 35), (76, true, 204), (77, true, 35), (78, true, 204), (79, true, 1019), (80, true, 1481), (81, true, 1688), (82, true, 1688), (83, true, 1131), (84, true, 1105), (85, true, 580), (86, true, 172), (87, true, 172), (88, true, 35), (89, true, 204), (90, true, 172), (91, true, 35), (92, true, 204), (93, true, 172), (94, true, 35), (95, true, 35), (96, true, 204), (97, true, 35), (98, true, 204), (99, true, 376), (100, true, 204), (101, true, 172), (102, true, 204), (103, true, 207), (104, true, 1105), (105, false, 5044), (106, false, 2477)])
    (bcert := [(366, false, 439), (1126, false, 204), (1134, false, 204), (1142, false, 204), (1158, false, 204), (1174, false, 32), (1190, false, 204), (1206, false, 32), (1222, false, 204), (1238, false, 32), (1254, false, 204), (1262, false, 204), (1270, false, 204), (1380, false, 376), (1381, false, 376), (1384, false, 376), (1385, false, 169), (1388, false, 376), (1389, false, 172), (1396, false, 376), (1400, false, 204), (1412, false, 376), (1413, false, 169), (1416, false, 376), (1417, false, 169), (1420, false, 172), (1428, false, 204), (1432, false, 204), (1444, false, 376), (1445, false, 169), (1448, false, 376), (1449, false, 169), (1452, false, 172), (1460, false, 204), (1464, false, 204), (1476, false, 376), (1477, false, 169), (1480, false, 376), (1484, false, 172), (1492, false, 204), (1508, false, 376), (1509, false, 172), (1512, false, 172), (1516, false, 376), (1517, false, 172), (1524, false, 376), (1540, false, 172), (1544, false, 172), (1548, false, 172), (1572, false, 172), (1576, false, 172), (1580, false, 172), (1604, false, 172)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R253J101t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
