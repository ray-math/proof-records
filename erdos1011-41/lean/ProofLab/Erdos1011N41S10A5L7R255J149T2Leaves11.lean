import ProofLab.Erdos1011N41S10A5L7R255J149T2Sparse11

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse11)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 12), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (26, true, 1), (27, true, 1), (28, true, 1), (29, true, 1), (33, true, 2), (44, true, 2), (45, true, 1), (46, true, 18), (48, true, 1), (49, true, 2), (52, true, 1), (55, true, 1), (63, true, 2), (75, true, 3), (77, true, 11), (80, true, 2), (82, true, 2), (83, true, 1), (84, true, 1), (85, true, 1), (87, true, 1), (88, true, 1), (91, true, 8), (93, true, 2), (94, true, 1), (95, true, 1), (96, true, 1), (97, true, 1), (98, true, 2), (100, true, 1), (101, true, 1), (102, true, 1), (107, true, 2), (110, true, 2), (111, true, 2), (118, true, 1), (122, true, 2), (123, true, 2), (124, true, 2), (179, true, 2), (180, false, 18), (181, true, 8), (182, true, 2), (183, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse11_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R255J149t2_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 255 149 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(902, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(876, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R255J149t2_sparse11)
    (cert := [(0, true, 176), (3, true, 132), (4, true, 264), (6, true, 176), (10, true, 220), (11, true, 264), (14, true, 132), (15, true, 132), (16, true, 198), (17, true, 88), (18, true, 132), (19, true, 88), (20, true, 44), (21, true, 44), (22, true, 132), (23, true, 132), (24, true, 132), (25, true, 132), (30, true, 12), (31, true, 12), (32, true, 12), (33, true, 66), (34, true, 132), (35, true, 132), (36, true, 12), (37, true, 12), (38, true, 12), (39, true, 12), (40, true, 12), (41, true, 12), (42, true, 12), (43, true, 12), (44, true, 132), (46, true, 2992), (47, true, 88), (49, true, 132), (50, true, 88), (51, true, 88), (53, true, 88), (54, true, 3014), (56, true, 44), (57, true, 132), (58, true, 132), (59, true, 132), (60, true, 88), (61, true, 88), (62, true, 88), (63, true, 418), (64, true, 88), (65, true, 88), (66, true, 132), (67, true, 132), (68, true, 132), (69, true, 132), (70, true, 132), (71, true, 132), (72, true, 132), (73, true, 132), (74, true, 264), (75, true, 66), (76, true, 88), (78, true, 264), (79, true, 264), (81, true, 88), (82, true, 418), (83, true, 132), (85, true, 198), (86, true, 264), (88, true, 264), (89, true, 132), (90, true, 264), (92, true, 88), (96, true, 330), (99, true, 44), (103, true, 132), (104, true, 132), (105, true, 132), (106, true, 88), (107, true, 418), (108, true, 66), (109, true, 132), (110, true, 132), (111, true, 418), (112, true, 88), (113, true, 132), (114, true, 132), (115, true, 132), (116, true, 132), (117, true, 132), (119, true, 165), (120, true, 132), (121, true, 264), (122, true, 176), (123, true, 264), (124, true, 132), (125, true, 120), (126, true, 12), (127, true, 12), (128, true, 12), (129, true, 12), (130, true, 12), (131, true, 12), (132, true, 12), (133, true, 12), (134, true, 12), (135, true, 12), (136, true, 12), (137, true, 88), (138, true, 88), (139, true, 88), (140, true, 88), (141, true, 44), (142, true, 132), (143, true, 132), (144, true, 132), (145, true, 88), (146, true, 88), (147, true, 88), (148, true, 88), (149, true, 88), (150, true, 88), (151, true, 132), (152, true, 132), (153, true, 132), (154, true, 132), (155, true, 132), (156, true, 132), (157, true, 132), (158, true, 132), (159, true, 88), (160, true, 88), (161, true, 88), (162, true, 88), (163, true, 44), (164, true, 132), (165, true, 132), (166, true, 132), (167, true, 88), (168, true, 88), (169, true, 88), (170, true, 88), (171, true, 132), (172, true, 132), (173, true, 132), (174, true, 132), (175, true, 132), (176, true, 120), (177, true, 44), (178, true, 88), (179, true, 132), (180, false, 2992), (181, true, 924), (182, true, 132), (183, true, 198), (184, false, 3014)])
    (bcert := [(1380, false, 120), (1381, false, 120), (1382, false, 120), (1384, false, 120), (1385, false, 32), (1388, false, 120), (1389, false, 120), (1390, false, 120), (1396, false, 120), (1397, false, 120), (1398, false, 120), (1400, false, 32), (1401, false, 32), (1412, false, 120), (1413, false, 120), (1414, false, 120), (1416, false, 120), (1417, false, 32), (1420, false, 120), (1421, false, 120), (1422, false, 120), (1444, false, 120), (1446, false, 120), (1448, false, 76), (1452, false, 120), (1454, false, 120), (1508, false, 120), (1509, false, 120), (1510, false, 120), (1512, false, 32), (1513, false, 32), (1516, false, 120), (1517, false, 120), (1518, false, 120), (1524, false, 120), (1525, false, 120), (1526, false, 120), (1528, false, 32), (1529, false, 32), (1540, false, 120), (1541, false, 120), (1542, false, 120), (1544, false, 32), (1545, false, 32), (1548, false, 120), (1549, false, 120), (1550, false, 120)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R255J149t2_sparse11_subset r hr


end ProofLab.Erdos1011N41
