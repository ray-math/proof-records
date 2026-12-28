import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse408

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf816 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse408)
    (cert := [(0, true, 22), (2, true, 22), (4, true, 22), (5, true, 22), (6, true, 22), (7, true, 22), (8, true, 22), (21, true, 18), (33, true, 18), (38, true, 11), (41, true, 11), (44, true, 11), (46, true, 6), (47, true, 8), (48, true, 4), (55, true, 14), (56, true, 4), (60, true, 18), (63, true, 18), (64, true, 158), (66, true, 22), (67, true, 22), (68, true, 11), (70, true, 22), (71, true, 22), (72, true, 22), (75, true, 22), (82, true, 18), (88, true, 11), (89, true, 11), (91, true, 11), (93, true, 11), (95, true, 18), (101, true, 18), (106, true, 4), (108, true, 14), (109, true, 18), (112, true, 11), (113, true, 11), (115, true, 11), (118, true, 18), (123, true, 18), (129, true, 16), (131, true, 2), (132, true, 18), (135, true, 11), (136, true, 22), (142, true, 18), (143, true, 22), (146, true, 11), (150, true, 11), (151, true, 11), (153, true, 11), (155, true, 4), (156, true, 14), (158, true, 18), (162, true, 18), (164, true, 18), (167, true, 8), (169, true, 4), (170, true, 6), (173, true, 7), (174, true, 4), (175, true, 22), (176, true, 22), (179, true, 22), (180, true, 22), (184, true, 55), (185, false, 158), (186, true, 66), (187, true, 11), (188, true, 22)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse408_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf817 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse408)
    (cert := [(0, true, 3960), (1, true, 2376), (2, true, 198), (3, true, 3366), (4, true, 1980), (6, true, 396), (7, true, 3762), (8, true, 3762), (9, true, 198), (10, true, 198), (11, true, 198), (12, true, 198), (13, true, 198), (14, true, 198), (15, true, 198), (16, true, 198), (17, true, 198), (18, true, 198), (19, true, 1710), (20, true, 1368), (22, true, 198), (23, true, 198), (24, true, 198), (25, true, 198), (26, true, 198), (27, true, 198), (28, true, 198), (29, true, 198), (30, true, 198), (31, true, 198), (32, true, 684), (33, true, 1368), (34, true, 1026), (35, true, 198), (36, true, 198), (37, true, 198), (39, true, 3762), (40, true, 3762), (42, true, 2376), (43, true, 1386), (45, true, 198), (49, true, 2394), (50, true, 684), (51, true, 198), (52, true, 198), (53, true, 198), (54, true, 3078), (57, true, 198), (58, true, 198), (59, true, 198), (61, true, 3078), (62, true, 3078), (65, true, 3762), (66, true, 3762), (67, true, 3762), (69, true, 14058), (73, true, 198), (74, true, 28602), (76, true, 198), (77, true, 198), (78, true, 198), (79, true, 198), (80, true, 198), (81, true, 198), (83, true, 3078), (84, true, 198), (85, true, 198), (86, true, 198), (87, true, 3762), (90, true, 3762), (92, true, 3762), (94, true, 198), (96, true, 3078), (97, true, 198), (98, true, 198), (99, true, 198), (100, true, 2052), (102, true, 1026), (103, true, 198), (104, true, 198), (105, true, 198), (107, true, 3078), (110, true, 3078), (111, true, 198), (112, true, 3762), (114, true, 3762), (116, true, 3762), (117, true, 198), (119, true, 3078), (120, true, 198), (121, true, 198), (122, true, 198), (124, true, 2736), (125, true, 342), (126, true, 198), (127, true, 198), (128, true, 198), (130, true, 3078), (133, true, 3078), (134, true, 198), (135, true, 418), (136, true, 418), (137, true, 4180), (138, true, 2090), (139, true, 418), (140, true, 684), (141, true, 2394), (143, true, 418), (144, true, 4180), (145, true, 418), (146, true, 2090), (147, true, 418), (148, true, 220), (149, true, 3982), (152, true, 7524), (154, true, 198), (157, true, 3078), (159, true, 3078), (160, true, 198), (161, true, 684), (163, true, 2394), (165, true, 3078), (166, true, 198), (168, true, 3078), (171, true, 1197), (172, true, 684), (175, true, 3960), (176, true, 1584), (177, true, 1980), (178, true, 3960), (179, true, 3960), (180, true, 3762), (181, true, 198), (182, false, 198), (184, true, 7524), (185, true, 3762), (187, false, 28602), (191, false, 3762), (192, false, 14058)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse408_subset r hr


end ProofLab.Erdos1011N41
