import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse97

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf194 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse97)
    (cert := [(0, true, 533), (1, true, 533), (2, true, 143), (3, true, 117), (4, true, 494), (5, true, 351), (6, true, 533), (7, true, 533), (8, true, 533), (9, true, 39), (10, true, 39), (11, true, 39), (12, true, 13), (13, true, 26), (14, true, 39), (15, true, 39), (16, true, 39), (17, true, 39), (18, true, 39), (19, true, 39), (20, true, 39), (21, true, 39), (22, true, 39), (23, true, 39), (24, true, 39), (25, true, 114), (26, true, 39), (27, true, 39), (28, true, 39), (29, true, 13), (30, true, 26), (31, true, 39), (32, true, 39), (33, true, 39), (34, true, 39), (35, true, 39), (36, true, 39), (37, true, 39), (38, true, 39), (39, true, 76), (40, true, 38), (41, true, 39), (42, true, 39), (43, true, 39), (44, true, 39), (45, true, 247), (46, true, 247), (47, true, 39), (48, true, 247), (49, true, 114), (50, true, 39), (51, true, 39), (52, true, 114), (53, true, 39), (54, true, 39), (55, true, 39), (56, true, 39), (57, true, 114), (58, true, 39), (59, true, 114), (60, true, 76), (61, true, 380), (62, true, 152), (63, true, 39), (64, true, 39), (65, true, 39), (66, true, 39), (67, true, 39), (68, true, 494), (69, true, 494), (70, true, 533), (71, true, 26), (72, true, 13), (73, true, 533), (74, true, 533), (75, true, 6016), (76, true, 39), (77, true, 39), (78, true, 39), (79, true, 39), (80, true, 39), (81, true, 39), (82, true, 114), (83, true, 39), (84, true, 39), (85, true, 39), (86, true, 39), (87, true, 494), (88, true, 533), (89, true, 247), (90, true, 247), (91, true, 39), (92, true, 247), (93, true, 114), (94, true, 39), (95, true, 39), (96, true, 114), (97, true, 39), (98, true, 39), (99, true, 39), (100, true, 39), (101, true, 114), (102, true, 39), (103, true, 114), (104, true, 608), (105, true, 39), (106, true, 39), (107, true, 39), (108, true, 39), (109, true, 247), (110, true, 247), (111, true, 39), (112, true, 247), (114, true, 114), (115, true, 39), (116, true, 39), (117, true, 114), (118, true, 39), (119, true, 39), (120, true, 39), (121, true, 26), (122, true, 13), (123, true, 114), (124, true, 39), (125, true, 114), (126, true, 608), (127, true, 39), (128, true, 39), (129, true, 39), (130, true, 39), (131, true, 494), (132, true, 130), (133, true, 117), (134, true, 114), (135, true, 247), (136, true, 494), (137, true, 39), (138, true, 286), (139, true, 39), (140, true, 416), (147, true, 114), (148, true, 114), (149, true, 266), (150, true, 342), (151, true, 39), (152, true, 114), (153, true, 39), (154, true, 114), (155, true, 608), (156, true, 39), (157, true, 39), (158, true, 39), (159, true, 39), (160, true, 114), (161, true, 39), (162, true, 608), (163, true, 39), (164, true, 114), (165, true, 133), (166, true, 494), (167, true, 533), (168, true, 494), (169, true, 533), (170, true, 494), (171, true, 494), (172, true, 39), (173, false, 608), (175, true, 1521), (176, false, 6016), (181, true, 1066), (182, true, 1027)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse97_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf195 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse97)
    (cert := [(113, true, 1), (141, true, 1), (142, true, 1), (143, true, 1), (144, true, 1), (145, true, 1), (146, true, 1), (179, false, 1), (180, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse97_subset r hr


end ProofLab.Erdos1011N41
