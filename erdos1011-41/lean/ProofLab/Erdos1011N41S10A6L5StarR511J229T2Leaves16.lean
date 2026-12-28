import ProofLab.Erdos1011N41S10A6L5StarR511J229T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse16)
    (cert := [(0, true, 16), (1, true, 18), (2, true, 2), (3, true, 18), (4, true, 18), (5, true, 18), (6, true, 18), (7, true, 18), (8, true, 18), (10, true, 18), (13, true, 18), (26, true, 18), (62, true, 14), (63, true, 2), (68, true, 16), (69, true, 16), (70, true, 14), (71, true, 16), (72, true, 14), (77, true, 18), (82, true, 18), (85, true, 18), (88, true, 18), (89, true, 18), (90, true, 36), (92, true, 16), (95, true, 16), (96, true, 16), (97, true, 10), (98, true, 2), (99, true, 2), (100, true, 12), (101, true, 2), (103, true, 4), (104, true, 4), (105, true, 6), (106, true, 12), (107, true, 2), (109, true, 4), (110, true, 4), (111, true, 6), (123, true, 16), (134, true, 16), (140, true, 4), (141, true, 12), (146, true, 16), (148, true, 16), (150, true, 7), (152, true, 2), (153, true, 18), (155, true, 18), (157, true, 18), (159, true, 18), (160, true, 18), (162, true, 18), (215, true, 18), (217, true, 18), (218, false, 166)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse16_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R511J229t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 511 229 2 ++ [⟨[(16, (1 : Int))], some (1 : Int), none⟩, ⟨[(9, (1 : Int))], none, some (0 : Int)⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(28, (1 : Int))], none, some (0 : Int)⟩, ⟨[(29, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R511J229t2_sparse16)
    (cert := [(0, true, 1), (2, true, 38), (4, true, 5), (5, true, 40), (6, true, 38), (7, true, 38), (8, true, 38), (9, true, 9), (10, true, 14), (11, true, 1), (12, true, 25), (13, true, 30), (14, true, 1), (15, true, 2), (16, true, 1), (17, true, 2), (18, true, 1), (19, true, 2), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 2), (24, true, 1), (25, true, 2), (27, true, 1), (28, true, 2), (29, true, 3), (30, true, 2), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 2), (35, true, 2), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 2), (40, true, 2), (41, true, 3), (42, true, 3), (43, true, 3), (44, true, 2), (45, true, 2), (46, true, 3), (47, true, 3), (48, true, 3), (49, true, 2), (50, true, 2), (51, true, 3), (52, true, 3), (53, true, 3), (54, true, 2), (55, true, 2), (56, true, 3), (57, true, 3), (58, true, 2), (59, true, 1), (60, true, 2), (61, true, 2), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 2), (68, true, 38), (69, true, 38), (70, true, 38), (71, true, 38), (72, true, 38), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (83, true, 1), (84, true, 1), (86, true, 1), (87, true, 1), (91, true, 38), (93, true, 1), (94, true, 1), (96, true, 38), (97, true, 10), (98, true, 14), (99, true, 14), (100, true, 37), (101, true, 1), (102, true, 2), (103, true, 2), (104, true, 35), (105, true, 1), (106, true, 24), (107, true, 14), (108, true, 13), (109, true, 14), (110, true, 7), (111, true, 30), (112, true, 1), (113, true, 2), (114, true, 2), (115, true, 2), (116, true, 1), (117, true, 1), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 1), (122, true, 1), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 1), (128, true, 1), (129, true, 2), (130, true, 2), (131, true, 2), (132, true, 1), (133, true, 1), (135, true, 2), (136, true, 2), (137, true, 2), (138, true, 1), (139, true, 1), (142, true, 2), (143, true, 2), (144, true, 2), (145, true, 1), (147, true, 1), (149, true, 2), (151, true, 19), (153, true, 41), (154, true, 41), (155, true, 41), (156, true, 39), (157, true, 39), (158, true, 34), (159, true, 41), (160, true, 41), (161, true, 41), (162, true, 38), (163, true, 1), (164, true, 1), (165, true, 1), (166, true, 1), (167, true, 1), (168, true, 1), (169, true, 1), (170, true, 1), (171, true, 1), (172, true, 1), (173, true, 1), (174, true, 1), (175, true, 1), (176, true, 1), (177, true, 1), (178, true, 2), (179, true, 1), (180, true, 2), (181, true, 2), (182, true, 2), (183, true, 1), (184, true, 1), (185, true, 2), (186, true, 2), (187, true, 2), (188, true, 1), (189, true, 1), (190, true, 2), (191, true, 2), (192, true, 2), (193, true, 1), (194, true, 1), (195, true, 2), (196, true, 2), (197, true, 2), (198, true, 1), (199, true, 1), (200, true, 2), (201, true, 2), (202, true, 2), (203, true, 1), (204, true, 1), (205, true, 2), (206, true, 2), (207, true, 2), (208, true, 1), (209, true, 1), (210, true, 2), (211, true, 1), (212, true, 1), (213, true, 1), (215, true, 39), (217, true, 40), (218, true, 40)])
    (bcert := [(1636, false, 1), (1637, false, 1), (1638, false, 1), (1640, false, 1), (1644, false, 1), (1652, false, 1), (1654, false, 1), (1656, false, 1), (1668, false, 1), (1669, false, 1), (1700, false, 1), (1701, false, 1), (1732, false, 1), (1733, false, 1), (1764, false, 1), (1765, false, 1), (1796, false, 1), (1797, false, 1), (1828, false, 1), (1829, false, 1), (1860, false, 1), (1861, false, 1), (1892, false, 1), (1894, false, 1), (1896, false, 1), (1908, false, 1), (1910, false, 1), (1912, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R511J229t2_sparse16_subset r hr


end ProofLab.Erdos1011N41
