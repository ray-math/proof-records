import ProofLab.Erdos1011N41S10A5L5R511J229T2Sparse9

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse9)
    (cert := [(0, true, 6770), (5, true, 480), (9, true, 6090), (11, true, 6090), (12, true, 6090), (13, true, 6090), (15, true, 650), (16, true, 510), (17, true, 650), (18, true, 510), (19, true, 650), (20, true, 510), (21, true, 650), (22, true, 510), (23, true, 650), (24, true, 510), (25, true, 650), (26, true, 510), (28, true, 6090), (29, true, 650), (30, true, 510), (31, true, 240), (32, true, 410), (33, true, 510), (34, true, 650), (35, true, 650), (36, true, 650), (37, true, 510), (38, true, 510), (39, true, 510), (40, true, 650), (41, true, 650), (42, true, 80), (43, true, 570), (44, true, 510), (45, true, 510), (46, true, 510), (47, true, 650), (48, true, 650), (49, true, 140), (50, true, 510), (51, true, 510), (52, true, 510), (53, true, 510), (54, true, 650), (55, true, 650), (56, true, 650), (57, true, 510), (58, true, 510), (59, true, 510), (60, true, 430), (61, true, 220), (62, true, 650), (63, true, 150), (64, true, 500), (65, true, 510), (66, true, 510), (67, true, 510), (68, true, 650), (69, true, 650), (70, true, 650), (71, true, 510), (72, true, 510), (73, true, 510), (74, true, 650), (75, true, 510), (76, true, 6090), (77, true, 6090), (78, true, 21840), (80, true, 6090), (81, true, 650), (82, true, 3300), (83, true, 2204), (84, true, 586), (85, true, 6090), (86, true, 6090), (87, true, 510), (89, true, 650), (90, true, 650), (91, true, 650), (92, true, 510), (93, true, 510), (94, true, 510), (95, true, 650), (96, true, 650), (97, true, 650), (98, true, 510), (99, true, 70), (100, true, 440), (101, true, 510), (102, true, 6090), (104, true, 650), (105, true, 650), (106, true, 650), (107, true, 510), (108, true, 510), (109, true, 510), (110, true, 650), (111, true, 650), (112, true, 650), (113, true, 510), (114, true, 510), (115, true, 510), (116, true, 6090), (118, true, 650), (119, true, 650), (120, true, 650), (121, true, 510), (122, true, 510), (123, true, 510), (124, true, 6090), (126, true, 650), (127, true, 650), (128, true, 650), (129, true, 510), (130, true, 510), (131, true, 510), (132, true, 2610), (133, true, 360), (134, true, 3120), (135, true, 6090), (137, true, 650), (138, true, 510), (139, true, 6090), (140, true, 6090), (142, true, 6090), (145, true, 650), (146, true, 76), (147, true, 3376), (148, true, 586), (149, true, 2204), (150, true, 4472), (151, true, 1618), (152, true, 968), (153, true, 1618), (154, true, 2204), (156, true, 3236), (157, true, 510), (158, true, 650), (159, true, 650), (160, true, 650), (161, true, 510), (162, true, 510), (163, true, 510), (164, true, 650), (165, true, 650), (166, true, 650), (167, true, 510), (168, true, 510), (169, true, 510), (170, true, 650), (171, true, 510), (172, true, 650), (173, true, 650), (174, true, 650), (175, true, 510), (176, true, 430), (177, true, 80), (178, true, 510), (179, true, 650), (180, true, 510), (181, true, 650), (182, true, 510), (183, true, 3045), (184, true, 7250), (185, true, 7250), (186, true, 7250), (187, true, 7250), (188, true, 7250), (189, true, 7250), (190, true, 1160), (191, true, 7250), (192, true, 7250), (193, true, 6090), (194, true, 510), (195, true, 650), (196, true, 6090), (197, false, 21840)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R511J229t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 511 229 2 ++ [⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R511J229t2_sparse9)
    (cert := [(1, true, 5), (2, true, 10), (3, true, 10), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 5), (8, true, 5), (9, true, 10), (10, true, 5), (11, true, 10), (12, true, 10), (13, true, 10), (14, true, 10), (27, true, 10), (76, true, 10), (77, true, 10), (79, true, 10), (80, true, 10), (82, true, 10), (85, true, 10), (86, true, 10), (88, true, 20), (103, true, 10), (117, true, 10), (125, true, 10), (132, true, 10), (136, true, 10), (139, true, 10), (140, true, 8), (141, true, 2), (142, true, 4), (143, true, 4), (144, true, 2), (146, true, 4), (147, true, 4), (148, true, 10), (150, true, 10), (154, true, 6), (155, true, 4), (183, true, 5), (188, true, 10), (190, true, 10), (191, true, 10), (193, true, 5), (196, true, 10), (197, true, 10), (198, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R511J229t2_sparse9_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
