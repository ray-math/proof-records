import ProofLab.Erdos1011N41S9A4L5R255J101T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t2_sparse1)
    (cert := [(1, true, 2), (2, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (13, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (28, true, 2), (30, true, 2), (51, true, 16), (53, true, 2), (54, true, 2), (56, true, 2), (59, true, 6), (64, true, 6), (69, true, 6), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (93, true, 3), (99, true, 2), (119, true, 4), (120, false, 16)])
    (bcert := [(358, false, 1), (364, false, 1), (372, false, 1), (484, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a4l5_R255J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 4 55 17 0 255 101 2 ++ [⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a4l5_R255J101t2_sparse1)
    (cert := [(0, true, 66), (3, true, 13), (4, true, 12), (5, true, 48), (7, true, 48), (8, true, 36), (9, true, 44), (10, true, 44), (12, true, 12), (14, true, 10), (15, true, 4), (16, true, 10), (17, true, 4), (21, true, 44), (22, true, 3), (23, true, 7), (24, true, 4), (25, true, 4), (26, true, 7), (27, true, 3), (28, true, 54), (29, true, 45), (30, true, 54), (31, true, 4), (32, true, 4), (33, true, 10), (34, true, 10), (35, true, 10), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 10), (42, true, 10), (43, true, 10), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 5), (49, true, 5), (50, true, 4), (52, true, 60), (53, true, 28), (54, true, 28), (55, true, 12), (56, true, 28), (57, true, 9), (58, true, 3), (60, true, 28), (61, true, 16), (62, true, 5), (63, true, 4), (65, true, 28), (66, true, 16), (67, true, 5), (68, true, 4), (70, true, 44), (72, true, 44), (74, true, 28), (75, true, 12), (76, true, 4), (77, true, 4), (78, true, 9), (79, true, 3), (80, true, 5), (81, true, 12), (82, true, 12), (83, true, 6), (84, true, 6), (85, true, 4), (86, true, 4), (87, true, 5), (88, true, 4), (89, true, 4), (90, true, 5), (91, true, 4), (92, true, 6), (93, true, 16), (94, true, 70), (95, true, 70), (96, true, 66), (97, true, 66), (98, true, 26), (99, true, 44), (100, true, 5), (101, true, 5), (102, true, 4), (103, true, 5), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 5), (108, true, 4), (109, true, 4), (110, true, 5), (111, true, 4), (112, true, 4), (113, true, 5), (114, true, 4), (115, true, 5), (116, true, 5), (117, true, 4), (119, true, 153), (120, true, 60)])
    (bcert := [(1380, false, 5), (1381, false, 5), (1382, false, 5), (1384, false, 5), (1385, false, 5), (1388, false, 5), (1390, false, 5), (1396, false, 5), (1398, false, 1), (1412, false, 5), (1413, false, 5), (1416, false, 5), (1417, false, 5), (1444, false, 5), (1445, false, 5), (1448, false, 5), (1449, false, 5), (1476, false, 5), (1477, false, 5), (1480, false, 5), (1508, false, 5), (1510, false, 5), (1516, false, 5), (1518, false, 5), (1524, false, 1), (1526, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a4l5_R255J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
