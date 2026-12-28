import ProofLab.Erdos1011N41S10A5L5R509J229T3Sparse23

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf46 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(524, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse23)
    (cert := [(53, true, 1), (54, true, 1), (55, true, 1), (173, true, 1), (182, false, 1), (185, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse23_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t3_leaf47 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 3 ++ [⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(516, (1 : Int))], some (1 : Int), none⟩, ⟨[(517, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t3_sparse23)
    (cert := [(0, true, 145), (1, true, 115), (2, true, 115), (3, true, 115), (4, true, 100), (5, true, 15), (6, true, 65), (7, true, 65), (8, true, 15), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 5), (13, true, 10), (14, true, 15), (15, true, 15), (16, true, 15), (17, true, 15), (18, true, 15), (19, true, 15), (20, true, 15), (21, true, 130), (22, true, 15), (23, true, 15), (24, true, 65), (25, true, 15), (26, true, 15), (27, true, 15), (28, true, 15), (29, true, 15), (30, true, 15), (31, true, 15), (32, true, 15), (33, true, 15), (34, true, 15), (35, true, 15), (36, true, 15), (37, true, 15), (38, true, 15), (39, true, 10), (40, true, 5), (41, true, 15), (42, true, 15), (43, true, 15), (44, true, 15), (45, true, 15), (46, true, 15), (47, true, 10), (48, true, 5), (49, true, 15), (50, true, 15), (51, true, 15), (52, true, 15), (54, true, 15), (56, true, 15), (57, true, 15), (58, true, 15), (59, true, 5), (60, true, 10), (61, true, 15), (62, true, 15), (63, true, 15), (64, true, 15), (65, true, 15), (66, true, 15), (67, true, 15), (68, true, 15), (69, true, 5), (70, true, 10), (71, true, 545), (72, true, 65), (73, true, 15), (74, true, 69), (75, true, 57), (76, true, 69), (77, true, 65), (78, true, 65), (79, true, 65), (80, true, 65), (81, true, 15), (82, true, 340), (83, true, 15), (84, true, 15), (85, true, 15), (86, true, 15), (87, true, 15), (88, true, 15), (89, true, 170), (90, true, 15), (91, true, 15), (92, true, 15), (93, true, 15), (94, true, 15), (95, true, 15), (96, true, 130), (97, true, 15), (98, true, 15), (99, true, 15), (100, true, 15), (101, true, 15), (102, true, 15), (103, true, 115), (104, true, 15), (105, true, 15), (106, true, 15), (107, true, 15), (108, true, 15), (109, true, 15), (110, true, 130), (111, true, 15), (112, true, 15), (113, true, 15), (114, true, 15), (115, true, 15), (116, true, 15), (117, true, 130), (118, true, 15), (119, true, 15), (120, true, 15), (121, true, 15), (122, true, 15), (123, true, 15), (124, true, 75), (125, true, 55), (126, true, 130), (127, true, 130), (128, true, 15), (129, true, 15), (130, true, 65), (131, true, 84), (132, true, 27), (133, true, 84), (134, true, 15), (135, true, 4), (136, true, 134), (137, true, 130), (138, true, 10), (139, true, 5), (140, true, 15), (141, true, 15), (142, true, 15), (143, true, 15), (144, true, 15), (145, true, 15), (146, true, 15), (147, true, 15), (148, true, 15), (149, true, 15), (150, true, 15), (151, true, 15), (152, true, 15), (153, true, 15), (154, true, 15), (155, true, 5), (156, true, 10), (157, true, 15), (158, true, 15), (159, true, 15), (160, true, 15), (161, true, 15), (162, true, 15), (163, true, 15), (164, true, 15), (165, true, 65), (166, true, 145), (167, true, 145), (168, true, 145), (169, true, 145), (170, true, 145), (171, true, 15), (172, true, 145), (173, true, 145), (174, true, 145), (175, true, 115), (176, true, 15), (177, true, 15), (179, false, 545), (180, false, 340), (181, false, 170), (184, true, 115)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R509J229t3_sparse23_subset r hr


end ProofLab.Erdos1011N41
