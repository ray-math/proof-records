import ProofLab.Erdos1011N41S10A5L7R503J149T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse5)
    (cert := [(0, true, 890), (1, true, 240), (2, true, 520), (4, true, 452), (5, true, 970), (6, true, 150), (7, true, 450), (8, true, 730), (9, true, 615), (10, true, 970), (12, true, 240), (13, true, 780), (14, true, 440), (15, true, 930), (16, true, 740), (18, true, 230), (19, true, 315), (20, true, 810), (22, true, 80), (25, true, 40), (26, true, 80), (27, true, 8), (28, true, 80), (29, true, 80), (30, true, 80), (31, true, 5), (32, true, 35), (33, true, 40), (35, true, 40), (37, true, 40), (39, true, 80), (41, true, 80), (42, true, 80), (43, true, 10), (44, true, 70), (46, true, 40), (48, true, 40), (49, true, 40), (51, true, 40), (53, true, 80), (54, true, 80), (55, true, 80), (56, true, 80), (57, true, 80), (58, true, 80), (59, true, 80), (60, true, 80), (62, true, 40), (64, true, 40), (66, true, 25), (67, true, 15), (68, true, 40), (70, true, 40), (71, true, 40), (74, true, 40), (76, true, 40), (77, true, 890), (80, true, 930), (81, true, 730), (82, true, 8), (86, true, 40), (87, true, 530), (88, true, 200), (89, true, 930), (93, true, 850), (94, true, 850), (95, true, 40), (98, true, 40), (101, true, 8), (102, true, 40), (103, true, 88), (104, true, 40), (105, true, 8), (106, true, 8), (108, true, 842), (109, true, 826), (111, true, 850), (112, true, 850), (113, true, 40), (114, true, 40), (115, true, 40), (116, true, 80), (117, true, 40), (119, true, 40), (122, true, 80), (124, true, 80), (127, true, 40), (131, true, 40), (132, true, 730), (134, true, 930), (136, true, 10), (137, true, 30), (138, true, 40), (139, true, 40), (143, true, 40), (145, true, 40), (147, true, 40), (149, true, 40), (151, true, 40), (153, true, 40), (155, true, 40), (156, true, 40), (157, true, 40), (158, true, 78), (159, true, 2), (160, true, 40), (161, true, 40), (162, true, 40), (163, true, 40), (165, true, 40), (166, true, 40), (169, true, 40), (170, true, 80), (173, true, 40), (175, true, 8), (176, true, 822), (177, true, 430), (178, true, 890), (179, true, 970), (180, true, 970), (181, true, 850), (183, true, 40), (184, true, 80), (185, true, 80), (186, true, 40), (187, true, 40), (188, true, 80), (189, true, 80), (190, true, 40), (191, true, 40), (192, true, 40), (193, true, 40), (194, true, 40), (195, true, 40), (196, true, 40), (197, true, 80), (198, true, 40), (199, true, 40), (200, true, 40), (201, true, 40), (202, true, 80), (203, true, 40), (204, true, 40), (205, true, 80), (206, true, 80), (207, true, 40), (208, true, 40), (209, true, 40), (210, true, 40), (211, true, 40), (212, true, 40), (213, true, 40), (214, true, 40), (215, true, 40), (216, true, 40), (217, true, 40), (218, true, 40), (219, true, 40), (220, true, 40), (221, true, 80), (222, true, 40), (223, true, 40), (224, true, 40), (225, true, 40), (226, true, 40), (227, true, 40), (228, true, 40), (229, true, 80), (230, true, 40), (231, true, 40), (232, true, 40), (233, true, 40), (234, true, 40), (236, true, 890), (237, true, 1700)])
    (bcert := [(1636, false, 40), (1637, false, 40), (1638, false, 40), (1640, false, 40), (1652, false, 40), (1656, false, 40), (1668, false, 40), (1669, false, 40), (1670, false, 40), (1700, false, 40), (1764, false, 40), (1768, false, 40), (1780, false, 40), (1784, false, 40), (1892, false, 40), (1893, false, 40), (1894, false, 40), (1924, false, 40), (1925, false, 40), (1926, false, 40)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse5)
    (cert := [(0, true, 70), (1, true, 170), (2, true, 170), (3, true, 170), (6, true, 90), (10, true, 240), (11, true, 80), (15, true, 170), (16, true, 35), (17, true, 170), (18, true, 100), (20, true, 340), (21, true, 35), (23, true, 35), (24, true, 35), (25, true, 70), (32, true, 70), (33, true, 70), (34, true, 55), (35, true, 15), (36, true, 30), (38, true, 40), (40, true, 35), (45, true, 70), (47, true, 70), (50, true, 70), (51, true, 5), (52, true, 65), (61, true, 70), (63, true, 10), (64, true, 60), (65, true, 25), (67, true, 45), (68, true, 15), (69, true, 55), (70, true, 70), (72, true, 70), (73, true, 70), (75, true, 70), (78, true, 35), (79, true, 205), (80, true, 205), (81, true, 135), (83, true, 35), (84, true, 170), (85, true, 170), (87, true, 238), (88, true, 69), (89, true, 238), (90, true, 70), (91, true, 2020), (92, true, 70), (94, true, 545), (96, true, 70), (97, true, 70), (99, true, 70), (100, true, 70), (107, true, 170), (109, true, 170), (110, true, 170), (118, true, 70), (120, true, 70), (121, true, 70), (123, true, 70), (125, true, 70), (126, true, 70), (128, true, 70), (129, true, 70), (130, true, 35), (132, true, 238), (133, true, 69), (134, true, 238), (135, true, 70), (140, true, 33), (141, true, 103), (142, true, 35), (144, true, 70), (146, true, 70), (148, true, 35), (150, true, 70), (152, true, 70), (154, true, 70), (164, true, 70), (167, true, 70), (168, true, 70), (171, true, 70), (172, true, 70), (174, true, 35), (176, true, 220), (177, true, 240), (178, true, 240), (179, true, 240), (180, true, 240), (181, true, 170), (182, true, 70), (235, true, 340), (236, false, 2055)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
