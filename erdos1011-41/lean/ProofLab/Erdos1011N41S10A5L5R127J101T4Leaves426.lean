import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse426

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf852 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse426)
    (cert := [(0, true, 2222), (4, true, 1441), (6, true, 2222), (11, true, 2090), (14, true, 132), (15, true, 132), (16, true, 132), (17, true, 132), (18, true, 132), (19, true, 132), (20, true, 132), (21, true, 132), (22, true, 132), (23, true, 132), (24, true, 132), (25, true, 132), (26, true, 132), (27, true, 110), (28, true, 22), (29, true, 132), (30, true, 1140), (31, true, 132), (32, true, 132), (33, true, 132), (34, true, 132), (35, true, 132), (36, true, 132), (37, true, 132), (38, true, 132), (39, true, 132), (40, true, 132), (41, true, 132), (42, true, 132), (43, true, 132), (44, true, 132), (45, true, 132), (46, true, 132), (47, true, 570), (48, true, 570), (49, true, 132), (50, true, 110), (51, true, 22), (52, true, 110), (53, true, 22), (54, true, 132), (56, true, 1045), (57, true, 1045), (58, true, 132), (59, true, 1045), (60, true, 132), (61, true, 190), (62, true, 950), (63, true, 132), (64, true, 132), (65, true, 132), (66, true, 132), (67, true, 132), (68, true, 760), (69, true, 380), (70, true, 132), (71, true, 132), (72, true, 132), (73, true, 132), (74, true, 1140), (75, true, 132), (76, true, 1140), (77, true, 132), (78, true, 2090), (79, true, 2090), (80, true, 1177), (81, true, 2222), (82, true, 2090), (83, true, 2090), (84, true, 2090), (85, true, 2090), (86, true, 2222), (87, true, 10751), (90, true, 2090), (91, true, 132), (92, true, 132), (93, true, 132), (94, true, 132), (95, true, 132), (96, true, 132), (97, true, 132), (98, true, 132), (99, true, 132), (100, true, 132), (101, true, 132), (102, true, 132), (103, true, 1140), (105, true, 132), (106, true, 132), (107, true, 132), (108, true, 132), (109, true, 396), (110, true, 649), (111, true, 1045), (113, true, 132), (114, true, 1045), (115, true, 132), (116, true, 1140), (118, true, 132), (119, true, 132), (120, true, 132), (121, true, 132), (122, true, 132), (123, true, 1140), (125, true, 132), (126, true, 132), (127, true, 132), (128, true, 132), (130, true, 1140), (131, true, 132), (133, true, 1140), (134, true, 110), (135, true, 22), (136, true, 1045), (138, true, 1045), (139, true, 132), (140, true, 1045), (142, true, 132), (143, true, 1140), (145, true, 132), (146, true, 132), (147, true, 132), (148, true, 132), (149, true, 132), (150, true, 1140), (152, true, 132), (153, true, 132), (154, true, 88), (155, true, 44), (156, true, 132), (158, true, 1140), (159, true, 132), (160, true, 380), (161, true, 760), (162, true, 132), (163, true, 1694), (165, true, 1441), (167, true, 1140), (168, true, 2090), (169, true, 1045), (173, true, 132), (178, true, 132), (180, true, 2222), (181, true, 781), (184, true, 1140), (185, true, 132), (187, true, 1140), (188, true, 132), (190, true, 1140), (191, true, 132), (194, true, 1140), (195, true, 132), (196, true, 190), (197, true, 950), (200, true, 95), (201, true, 950), (202, true, 2222), (203, true, 2222), (204, true, 2222), (205, true, 2222), (206, true, 2222), (207, true, 2090), (208, true, 132), (209, true, 18161), (210, false, 10751), (211, true, 2090)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse426_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf853 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse426)
    (cert := [(1, true, 60), (2, true, 10), (3, true, 130), (5, true, 190), (6, true, 190), (7, true, 50), (8, true, 190), (9, true, 130), (10, true, 190), (11, true, 190), (12, true, 190), (13, true, 190), (30, true, 30), (48, true, 30), (55, true, 180), (56, true, 10), (57, true, 190), (59, true, 190), (62, true, 30), (68, true, 30), (74, true, 30), (76, true, 30), (82, true, 190), (83, true, 190), (84, true, 190), (85, true, 190), (88, true, 190), (89, true, 1270), (104, true, 30), (110, true, 190), (112, true, 190), (114, true, 190), (117, true, 30), (124, true, 30), (129, true, 30), (132, true, 30), (137, true, 190), (138, true, 190), (140, true, 38), (141, true, 152), (144, true, 30), (151, true, 30), (157, true, 30), (160, true, 30), (164, true, 380), (166, true, 30), (168, true, 190), (170, true, 76), (171, true, 38), (172, true, 76), (174, true, 190), (175, true, 38), (176, true, 38), (177, true, 228), (179, true, 152), (182, true, 190), (183, true, 30), (186, true, 30), (189, true, 30), (192, true, 10), (193, true, 20), (196, true, 30), (198, true, 30), (199, true, 65), (202, true, 130), (203, true, 190), (204, true, 190), (205, true, 190), (206, true, 190), (207, true, 190), (209, true, 760), (210, true, 190), (211, false, 1270)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse426_subset r hr


end ProofLab.Erdos1011N41
