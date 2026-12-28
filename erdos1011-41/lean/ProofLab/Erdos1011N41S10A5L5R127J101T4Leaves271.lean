import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse271

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf542 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse271)
    (cert := [(0, true, 30), (2, true, 414), (4, true, 684), (6, true, 414), (9, true, 684), (11, true, 684), (12, true, 684), (13, true, 114), (14, true, 30), (15, true, 30), (16, true, 30), (17, true, 30), (18, true, 30), (19, true, 30), (20, true, 30), (21, true, 30), (22, true, 30), (23, true, 30), (24, true, 684), (25, true, 114), (26, true, 30), (27, true, 30), (28, true, 30), (29, true, 30), (30, true, 30), (31, true, 30), (32, true, 30), (33, true, 30), (34, true, 30), (35, true, 30), (36, true, 114), (37, true, 684), (38, true, 30), (39, true, 30), (40, true, 30), (42, true, 798), (43, true, 798), (44, true, 474), (45, true, 324), (47, true, 30), (48, true, 570), (50, true, 228), (51, true, 30), (52, true, 30), (53, true, 30), (54, true, 342), (55, true, 456), (56, true, 30), (57, true, 30), (58, true, 30), (59, true, 342), (60, true, 456), (62, true, 114), (63, true, 684), (64, true, 6498), (65, true, 1710), (66, true, 3282), (68, true, 30), (69, true, 1710), (70, true, 30), (71, true, 30), (72, true, 30), (73, true, 684), (74, true, 30), (75, true, 30), (76, true, 30), (77, true, 798), (79, true, 30), (80, true, 30), (81, true, 30), (83, true, 798), (85, true, 798), (87, true, 798), (89, true, 30), (90, true, 798), (91, true, 30), (92, true, 30), (93, true, 30), (94, true, 798), (96, true, 30), (97, true, 30), (98, true, 30), (99, true, 798), (101, true, 798), (102, true, 30), (103, true, 210), (104, true, 588), (105, true, 490), (106, true, 308), (108, true, 798), (109, true, 30), (110, true, 798), (112, true, 30), (113, true, 30), (114, true, 30), (115, true, 684), (118, true, 798), (120, true, 30), (121, true, 30), (122, true, 30), (123, true, 798), (124, true, 798), (125, true, 30), (126, true, 812), (127, true, 686), (128, true, 98), (130, true, 798), (131, true, 98), (132, true, 406), (133, true, 98), (134, true, 98), (135, true, 896), (136, true, 182), (137, true, 896), (138, true, 84), (140, true, 1596), (142, true, 684), (143, true, 114), (144, true, 30), (145, true, 798), (146, true, 798), (147, true, 30), (148, true, 798), (149, true, 798), (150, true, 30), (151, true, 798), (152, true, 399), (153, true, 714), (154, true, 300), (155, true, 300), (156, true, 714), (157, true, 714), (158, true, 684), (159, true, 30), (160, false, 30), (161, false, 6498), (162, false, 1710), (163, false, 1710), (165, true, 684), (167, true, 684), (168, false, 3282)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse271_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf543 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(932, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(750, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse271)
    (cert := [(1, true, 2), (3, true, 2), (4, true, 2), (5, true, 8), (7, true, 2), (8, true, 8), (9, true, 2), (10, true, 8), (11, true, 2), (12, true, 2), (25, true, 2), (36, true, 2), (41, true, 2), (43, true, 2), (46, true, 2), (49, true, 2), (55, true, 2), (61, true, 2), (63, true, 2), (64, true, 8), (65, true, 30), (67, true, 2), (69, true, 2), (78, true, 2), (82, true, 2), (84, true, 2), (86, true, 6), (88, true, 2), (90, true, 2), (95, true, 2), (99, true, 2), (100, true, 2), (103, true, 2), (105, true, 2), (107, true, 2), (111, true, 2), (115, true, 2), (116, true, 2), (117, true, 2), (119, true, 2), (123, true, 2), (124, true, 2), (129, true, 4), (130, true, 2), (131, true, 4), (138, true, 2), (139, true, 2), (141, true, 2), (142, true, 2), (145, true, 2), (146, true, 2), (148, true, 2), (149, true, 2), (151, true, 2), (152, true, 1), (154, true, 2), (155, true, 2), (157, true, 2), (158, true, 2), (161, false, 8), (162, false, 30), (163, false, 2), (167, true, 6), (168, true, 2), (169, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse271_subset r hr


end ProofLab.Erdos1011N41
