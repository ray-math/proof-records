import ProofLab.Erdos1011N41S10A5L7R247J149T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse1)
    (cert := [(5, true, 1), (31, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (115, true, 1), (169, false, 1), (172, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse1_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t2_sparse1)
    (cert := [(0, true, 72), (1, true, 9), (2, true, 27), (3, true, 81), (4, true, 72), (5, true, 72), (6, true, 45), (7, true, 45), (8, true, 27), (9, true, 27), (10, true, 18), (11, true, 27), (12, true, 18), (13, true, 9), (14, true, 18), (15, true, 9), (16, true, 18), (17, true, 9), (18, true, 90), (19, true, 18), (20, true, 90), (21, true, 45), (22, true, 45), (23, true, 18), (24, true, 18), (25, true, 18), (26, true, 18), (27, true, 9), (28, true, 9), (29, true, 45), (30, true, 45), (36, true, 1017), (37, true, 351), (38, true, 27), (39, true, 80), (40, true, 10), (41, true, 27), (42, true, 45), (43, true, 27), (44, true, 90), (45, true, 990), (46, true, 27), (47, true, 90), (48, true, 27), (49, true, 27), (50, true, 27), (51, true, 45), (52, true, 27), (53, true, 45), (54, true, 45), (55, true, 45), (56, true, 18), (57, true, 135), (58, true, 27), (59, true, 27), (60, true, 27), (61, true, 27), (62, true, 27), (63, true, 27), (64, true, 27), (65, true, 27), (66, true, 27), (67, true, 27), (68, true, 27), (69, true, 90), (70, true, 45), (71, true, 18), (72, true, 20), (73, true, 10), (74, true, 50), (75, true, 100), (76, true, 45), (77, true, 18), (78, true, 135), (79, true, 90), (80, true, 27), (81, true, 10), (82, true, 100), (83, true, 50), (84, true, 10), (85, true, 10), (86, true, 1), (87, true, 91), (88, true, 90), (89, true, 27), (90, true, 180), (91, true, 90), (92, true, 27), (93, true, 27), (94, true, 27), (95, true, 45), (96, true, 18), (97, true, 135), (98, true, 18), (99, true, 9), (100, true, 126), (101, true, 18), (102, true, 135), (103, true, 108), (104, true, 27), (105, true, 27), (106, true, 27), (107, true, 27), (108, true, 27), (109, true, 27), (110, true, 9), (111, true, 36), (112, true, 72), (113, true, 72), (114, true, 99), (115, true, 99), (116, true, 45), (117, true, 27), (118, true, 27), (119, true, 27), (120, true, 27), (121, true, 27), (122, true, 27), (123, true, 27), (124, true, 27), (125, true, 27), (126, true, 27), (127, true, 27), (128, true, 27), (129, true, 27), (130, true, 27), (131, true, 27), (132, true, 27), (133, true, 27), (134, true, 27), (135, true, 27), (136, true, 27), (137, true, 27), (138, true, 27), (139, true, 27), (140, true, 27), (141, true, 27), (142, true, 27), (143, true, 27), (144, true, 27), (145, true, 27), (146, true, 27), (147, true, 27), (148, true, 27), (149, true, 27), (150, true, 27), (151, true, 27), (152, true, 27), (153, true, 27), (154, true, 27), (155, true, 27), (156, true, 27), (157, true, 27), (158, true, 27), (159, true, 27), (160, true, 27), (161, true, 27), (162, true, 27), (165, false, 990), (166, false, 1017), (167, false, 351), (171, true, 45)])
    (bcert := [(1132, false, 27), (1133, false, 27), (1134, false, 27), (1164, false, 27), (1165, false, 27), (1166, false, 27), (1196, false, 27), (1198, false, 27), (1260, false, 27), (1262, false, 27), (1292, false, 27), (1294, false, 27), (1380, false, 27), (1381, false, 27), (1382, false, 27), (1384, false, 27), (1388, false, 27), (1389, false, 27), (1390, false, 27), (1396, false, 27), (1398, false, 27), (1400, false, 27), (1412, false, 27), (1413, false, 27), (1414, false, 27), (1416, false, 27), (1420, false, 27), (1421, false, 27), (1422, false, 27), (1444, false, 27), (1446, false, 27), (1452, false, 27), (1454, false, 27), (1508, false, 27), (1510, false, 27), (1512, false, 27), (1516, false, 27), (1518, false, 27), (1524, false, 27), (1526, false, 27), (1528, false, 27), (1540, false, 27), (1542, false, 27), (1544, false, 27), (1548, false, 27), (1550, false, 27)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t2_sparse1_subset r hr


end ProofLab.Erdos1011N41
