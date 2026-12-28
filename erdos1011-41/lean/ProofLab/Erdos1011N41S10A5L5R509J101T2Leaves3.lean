import ProofLab.Erdos1011N41S10A5L5R509J101T2Sparse3

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse3)
    (cert := [(0, true, 196), (2, true, 106), (6, true, 142), (7, true, 145), (8, true, 3), (9, true, 3), (10, true, 175), (12, true, 100), (13, true, 97), (14, true, 172), (15, true, 172), (16, true, 99), (17, true, 102), (22, true, 57), (24, true, 226), (25, true, 3), (26, true, 24), (27, true, 3), (28, true, 24), (32, true, 3), (33, true, 24), (34, true, 3), (35, true, 24), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 14), (40, true, 10), (41, true, 24), (42, true, 24), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 24), (47, true, 24), (48, true, 24), (49, true, 3), (50, true, 3), (51, true, 3), (52, true, 24), (53, true, 24), (54, true, 24), (55, true, 3), (56, true, 24), (57, true, 3), (58, true, 3), (59, true, 3), (60, true, 24), (61, true, 23), (62, true, 1), (63, true, 24), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 24), (68, true, 24), (69, true, 24), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 24), (74, true, 24), (75, true, 24), (76, true, 3), (77, true, 24), (78, true, 3), (79, true, 3), (80, true, 3), (81, true, 24), (82, true, 24), (83, true, 24), (84, true, 3), (85, true, 3), (86, true, 3), (87, true, 24), (88, true, 24), (89, true, 1), (90, true, 23), (91, true, 3), (92, true, 24), (93, true, 196), (95, true, 3), (96, true, 54), (97, true, 172), (98, true, 172), (99, true, 229), (103, true, 199), (105, true, 3), (106, true, 24), (108, true, 3), (109, true, 24), (117, true, 199), (118, true, 199), (119, true, 3), (120, true, 23), (121, true, 1), (122, true, 3), (123, true, 199), (125, true, 199), (126, true, 3), (127, true, 3), (128, true, 27), (129, true, 24), (130, true, 24), (131, true, 3), (132, true, 3), (133, true, 3), (134, true, 24), (135, true, 24), (136, true, 24), (137, true, 3), (138, true, 3), (139, true, 3), (140, true, 24), (141, true, 24), (142, true, 14), (143, true, 10), (144, true, 3), (145, true, 24), (146, true, 3), (147, true, 199), (149, true, 199), (150, true, 3), (151, true, 3), (152, true, 27), (153, true, 24), (154, true, 24), (155, true, 3), (156, true, 3), (157, true, 3), (158, true, 24), (159, true, 24), (160, true, 24), (161, true, 3), (162, true, 3), (163, true, 3), (164, true, 24), (165, true, 24), (166, true, 24), (167, true, 3), (168, true, 7), (169, true, 17), (170, true, 3), (171, true, 3), (172, true, 3), (173, true, 24), (174, true, 24), (175, true, 24), (176, true, 3), (177, true, 24), (178, true, 3), (179, true, 24), (181, true, 199), (182, true, 196), (183, true, 196), (184, true, 199), (185, true, 199), (186, true, 199), (187, true, 66), (188, true, 24), (189, true, 3), (190, true, 196), (191, false, 51), (193, true, 229), (194, false, 51), (196, true, 199), (197, false, 422)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 101 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], some (1 : Int), none⟩, ⟨[(900, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], some (1 : Int), none⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J101t2_sparse3)
    (cert := [(1, true, 8), (3, true, 4), (4, true, 6), (5, true, 2), (6, true, 2), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (18, true, 6), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 2), (24, true, 10), (29, true, 6), (30, true, 8), (31, true, 4), (93, true, 4), (94, true, 82), (96, true, 8), (97, true, 2), (98, true, 8), (100, true, 8), (101, true, 2), (102, true, 8), (104, true, 18), (107, true, 18), (110, true, 4), (111, true, 8), (112, true, 6), (113, true, 8), (114, true, 8), (115, true, 2), (116, true, 18), (117, true, 36), (123, true, 8), (124, true, 2), (125, true, 8), (147, true, 8), (148, true, 2), (149, true, 8), (180, true, 9), (183, true, 2), (187, true, 4), (190, true, 4), (198, false, 82)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J101t2_sparse3_subset r hr


end ProofLab.Erdos1011N41
