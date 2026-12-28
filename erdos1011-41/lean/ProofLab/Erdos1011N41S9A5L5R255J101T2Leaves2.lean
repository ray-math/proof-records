import ProofLab.Erdos1011N41S9A5L5R255J101T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse2)
    (cert := [(0, true, 76), (1, true, 57), (3, true, 7), (4, true, 69), (5, true, 69), (6, true, 62), (8, true, 7), (9, true, 14), (10, true, 7), (11, true, 14), (12, true, 7), (13, true, 14), (15, true, 7), (17, true, 14), (18, true, 7), (19, true, 7), (20, true, 7), (21, true, 14), (22, true, 12), (23, true, 2), (24, true, 14), (26, true, 7), (28, true, 7), (29, true, 7), (31, true, 14), (32, true, 14), (33, true, 14), (36, true, 7), (37, true, 7), (40, true, 7), (41, true, 4), (42, true, 10), (43, true, 1), (44, true, 13), (45, true, 11), (46, true, 3), (47, true, 62), (48, true, 62), (49, true, 62), (50, true, 62), (51, true, 26), (52, true, 15), (53, true, 21), (54, true, 76), (55, true, 7), (57, true, 69), (58, true, 7), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 7), (63, true, 62), (64, true, 7), (65, true, 7), (67, true, 62), (68, true, 62), (69, true, 7), (70, true, 48), (71, true, 14), (72, true, 21), (73, true, 6), (74, true, 35), (76, true, 62), (77, true, 62), (79, true, 7), (80, true, 7), (82, true, 5), (83, true, 2), (86, true, 7), (87, true, 7), (88, true, 7), (90, true, 7), (92, true, 7), (94, true, 7), (95, true, 6), (96, true, 1), (98, true, 7), (99, true, 7), (101, true, 7), (102, true, 7), (105, true, 7), (106, true, 31), (107, true, 76), (108, true, 76), (109, true, 83), (110, true, 83), (111, true, 83), (112, true, 62), (113, true, 7), (114, true, 7), (115, true, 7), (116, true, 7), (117, true, 7), (118, true, 7), (119, true, 7), (120, true, 7), (121, true, 7), (122, true, 7), (123, true, 7), (124, true, 7), (125, true, 7), (126, true, 7), (127, true, 7), (128, true, 7), (129, true, 7), (130, true, 7), (131, true, 7), (132, true, 7), (133, true, 7), (134, true, 7), (135, true, 7), (136, true, 7), (137, true, 7), (138, true, 7), (139, true, 62), (140, true, 62), (141, false, 7), (142, true, 14), (143, true, 69), (144, false, 69)])
    (bcert := [(1380, false, 7), (1381, false, 7), (1382, false, 7), (1384, false, 7), (1388, false, 7), (1390, false, 7), (1396, false, 7), (1398, false, 7), (1412, false, 7), (1416, false, 7), (1444, false, 7), (1448, false, 7), (1476, false, 7), (1480, false, 7), (1508, false, 7), (1510, false, 7), (1516, false, 7), (1518, false, 7), (1524, false, 7), (1526, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s9a5l5_R255J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 55 16 0 255 101 2 ++ [⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(396, (1 : Int))], some (1 : Int), none⟩, ⟨[(372, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩, ⟨[(500, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s9a5l5_R255J101t2_sparse2)
    (cert := [(0, true, 22), (1, true, 16), (2, true, 2), (4, true, 20), (5, true, 20), (6, true, 18), (7, true, 2), (8, true, 2), (9, true, 4), (10, true, 2), (11, true, 4), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 4), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 4), (24, true, 4), (25, true, 2), (27, true, 2), (30, true, 2), (31, true, 4), (32, true, 4), (34, true, 4), (35, true, 2), (38, true, 2), (39, true, 2), (42, true, 4), (43, true, 4), (45, true, 4), (47, true, 18), (48, true, 18), (49, true, 18), (50, true, 18), (51, true, 8), (52, true, 4), (53, true, 6), (54, true, 22), (56, true, 18), (57, true, 20), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 2), (63, true, 18), (64, true, 2), (66, true, 2), (67, true, 18), (68, true, 18), (69, true, 2), (70, true, 12), (71, true, 6), (72, true, 6), (74, true, 12), (75, true, 2), (78, true, 18), (79, true, 2), (81, true, 2), (84, true, 2), (85, true, 2), (87, true, 2), (88, true, 2), (89, true, 2), (91, true, 2), (93, true, 2), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (103, true, 2), (104, true, 2), (106, true, 9), (107, true, 22), (108, true, 22), (109, true, 24), (110, true, 22), (111, true, 24), (112, true, 18), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 2), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 2), (128, true, 2), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 2), (133, true, 2), (134, true, 2), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 2), (139, true, 18), (140, true, 18), (141, false, 2), (142, true, 4), (143, true, 20), (145, false, 20)])
    (bcert := [(1380, false, 2), (1381, false, 2), (1382, false, 2), (1384, false, 2), (1388, false, 2), (1390, false, 2), (1396, false, 2), (1398, false, 2), (1412, false, 2), (1416, false, 2), (1444, false, 2), (1448, false, 2), (1476, false, 2), (1480, false, 2), (1508, false, 2), (1510, false, 2), (1516, false, 2), (1518, false, 2), (1524, false, 2), (1526, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s9a5l5_R255J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
