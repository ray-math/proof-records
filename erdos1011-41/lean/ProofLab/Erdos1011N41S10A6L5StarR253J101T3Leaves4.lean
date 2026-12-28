import ProofLab.Erdos1011N41S10A6L5StarR253J101T3Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse4)
    (cert := [(0, true, 2747), (1, true, 1574), (2, true, 1353), (3, true, 3536), (4, true, 822), (6, true, 1757), (8, true, 1457), (9, true, 3569), (10, true, 2216), (11, true, 3536), (12, true, 264), (13, true, 3536), (14, true, 3536), (15, true, 3305), (16, true, 33), (17, true, 33), (18, true, 22), (19, true, 3247), (20, true, 3569), (21, true, 3503), (23, true, 33), (24, true, 33), (26, true, 388), (27, true, 33), (28, true, 33), (29, true, 33), (30, true, 33), (31, true, 33), (32, true, 33), (33, true, 33), (34, true, 33), (35, true, 33), (36, true, 33), (37, true, 33), (38, true, 33), (39, true, 33), (40, true, 33), (41, true, 33), (42, true, 33), (43, true, 33), (44, true, 33), (45, true, 1779), (48, true, 1779), (49, true, 388), (50, true, 33), (51, true, 388), (53, true, 33), (54, true, 388), (55, true, 388), (57, true, 388), (59, true, 3148), (60, true, 798), (61, true, 33), (62, true, 33), (64, true, 1779), (65, true, 33), (66, true, 33), (67, true, 33), (68, true, 33), (69, true, 33), (70, true, 33), (71, true, 33), (72, true, 33), (73, true, 33), (74, true, 33), (75, true, 33), (76, true, 33), (77, true, 33), (78, true, 33), (79, true, 33), (80, true, 33), (81, true, 33), (82, true, 33), (83, true, 33), (84, true, 33), (85, true, 1779), (87, true, 1779), (88, true, 35712), (89, true, 28830), (90, true, 388), (91, true, 33), (93, true, 388), (94, true, 33), (95, true, 388), (96, true, 388), (98, true, 388), (99, true, 3946), (100, true, 33), (101, true, 33), (103, true, 1779), (104, true, 33), (105, true, 33), (106, true, 33), (107, true, 33), (108, true, 3313), (112, true, 33), (113, true, 33), (114, true, 33), (115, true, 33), (116, true, 33), (117, true, 33), (118, true, 33), (119, true, 33), (120, true, 33), (121, true, 33), (122, true, 33), (123, true, 33), (124, true, 33), (125, true, 33), (126, true, 33), (127, true, 388), (129, true, 1779), (130, true, 33), (131, true, 11), (132, true, 3536), (134, true, 1790), (135, true, 1779), (136, true, 3536), (137, true, 11), (138, true, 1790), (139, true, 388), (140, true, 388), (141, true, 388), (142, true, 3946), (144, true, 33), (145, true, 388), (146, true, 388), (147, true, 388), (149, true, 3946), (150, true, 33), (151, true, 66), (152, true, 322), (153, true, 3946), (154, true, 798), (155, true, 3148), (156, true, 798), (157, true, 3148), (159, true, 7504), (160, true, 33), (161, true, 1757), (162, true, 22), (163, true, 33), (164, true, 1746), (166, true, 3591), (168, true, 33), (169, true, 33), (170, true, 33), (171, true, 33), (172, true, 33), (173, true, 33), (174, true, 33), (175, true, 33), (176, true, 33), (177, true, 33), (178, true, 33), (179, true, 33), (180, true, 33), (181, true, 33), (182, true, 33), (183, true, 33), (184, true, 388), (185, true, 1391), (186, true, 30792), (187, true, 3536), (188, true, 3536), (189, true, 3536), (190, true, 3181), (191, true, 3536), (192, true, 33), (193, true, 35712), (194, false, 28830), (195, false, 3313)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse4_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R253J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 253 101 3 ++ [⟨[(644, (1 : Int))], none, some (0 : Int)⟩, ⟨[(645, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(908, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R253J101t3_sparse4)
    (cert := [(0, true, 26), (2, true, 15), (3, true, 10), (5, true, 10), (6, true, 20), (7, true, 15), (9, true, 30), (10, true, 15), (11, true, 30), (12, true, 15), (13, true, 60), (14, true, 30), (15, true, 15), (18, true, 10), (21, true, 30), (22, true, 30), (25, true, 4), (45, true, 10), (46, true, 10), (47, true, 10), (48, true, 10), (49, true, 4), (52, true, 4), (54, true, 4), (56, true, 4), (58, true, 4), (59, true, 26), (60, true, 18), (63, true, 20), (85, true, 20), (86, true, 20), (89, true, 284), (90, true, 4), (92, true, 30), (93, true, 4), (95, true, 4), (97, true, 4), (98, true, 4), (99, true, 44), (102, true, 20), (109, true, 30), (110, true, 374), (111, true, 30), (127, true, 4), (128, true, 10), (129, true, 10), (132, true, 40), (133, true, 20), (135, true, 20), (138, true, 60), (139, true, 4), (140, true, 4), (141, true, 4), (142, true, 44), (143, true, 30), (145, true, 4), (146, true, 4), (148, true, 4), (149, true, 44), (152, true, 4), (153, true, 44), (154, true, 26), (155, true, 18), (156, true, 4), (157, true, 22), (158, true, 18), (159, true, 84), (161, true, 20), (165, true, 10), (167, true, 50), (184, true, 4), (185, true, 16), (186, true, 314), (187, true, 30), (188, true, 30), (189, true, 30), (190, true, 30), (191, true, 5), (194, false, 284), (195, true, 434), (196, false, 30), (197, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R253J101t3_sparse4_subset r hr


end ProofLab.Erdos1011N41
