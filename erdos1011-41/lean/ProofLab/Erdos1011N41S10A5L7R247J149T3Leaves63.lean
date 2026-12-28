import ProofLab.Erdos1011N41S10A5L7R247J149T3Sparse63

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf126 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse63)
    (cert := [(0, true, 883), (1, true, 177), (3, true, 431), (4, true, 430), (5, true, 276), (6, true, 1742), (7, true, 361), (8, true, 431), (9, true, 1291), (10, true, 292), (11, true, 430), (12, true, 860), (13, true, 22), (14, true, 22), (15, true, 22), (16, true, 1), (18, true, 22), (19, true, 22), (20, true, 15), (21, true, 7), (22, true, 23), (23, true, 1), (24, true, 23), (25, true, 23), (26, true, 1), (27, true, 215), (28, true, 22), (31, true, 23), (32, true, 23), (33, true, 23), (34, true, 215), (35, true, 23), (37, true, 45), (38, true, 170), (39, true, 22), (40, true, 23), (43, true, 1), (44, true, 1), (45, true, 23), (47, true, 23), (49, true, 430), (51, true, 23), (52, true, 23), (53, true, 23), (54, true, 23), (55, true, 23), (56, true, 23), (57, true, 23), (58, true, 23), (59, true, 23), (60, true, 499), (61, true, 1720), (62, true, 1), (63, true, 23), (64, true, 1721), (65, true, 998), (66, true, 1143), (67, true, 1720), (68, true, 23), (70, true, 860), (72, true, 1720), (73, true, 1), (74, true, 215), (75, true, 1721), (76, true, 22), (78, true, 23), (79, true, 215), (80, true, 215), (81, true, 23), (82, true, 23), (84, true, 215), (85, true, 23), (88, true, 452), (89, true, 452), (90, true, 1313), (91, true, 22), (93, true, 23), (95, true, 1), (96, true, 1), (98, true, 23), (100, true, 23), (103, true, 430), (104, true, 23), (105, true, 23), (106, true, 23), (107, true, 23), (108, true, 23), (109, true, 23), (110, true, 23), (111, true, 23), (112, true, 23), (113, true, 1), (114, true, 23), (115, true, 23), (116, true, 215), (118, true, 1), (120, true, 215), (123, true, 430), (125, true, 22), (127, true, 430), (129, true, 215), (130, true, 23), (131, true, 23), (132, true, 23), (133, true, 407), (134, true, 215), (136, true, 23), (137, true, 23), (139, true, 215), (142, true, 645), (143, true, 22), (145, true, 23), (147, true, 430), (148, true, 1), (150, true, 312), (151, true, 119), (153, true, 23), (156, true, 430), (157, true, 23), (159, true, 430), (160, true, 23), (161, true, 23), (162, true, 23), (163, true, 23), (164, true, 23), (165, true, 23), (166, true, 1), (169, true, 215), (170, true, 882), (171, true, 883), (172, true, 1743), (173, true, 1742), (174, true, 430), (175, true, 1), (176, true, 22), (179, true, 430), (181, true, 860), (182, true, 2219), (183, true, 2002), (184, true, 5582), (185, true, 1720), (186, true, 1721)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse63_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R247J149t3_leaf127 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(556, (1 : Int))], some (1 : Int), none⟩, ⟨[(558, (1 : Int))], some (1 : Int), none⟩, ⟨[(566, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩, ⟨[(1294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R247J149t3_sparse63)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 10), (5, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (17, true, 6), (20, true, 10), (21, true, 10), (27, true, 5), (29, true, 2), (30, true, 4), (34, true, 5), (36, true, 5), (41, true, 2), (42, true, 4), (44, true, 6), (46, true, 6), (48, true, 6), (49, true, 6), (50, true, 10), (69, true, 42), (71, true, 18), (74, true, 5), (77, true, 6), (83, true, 5), (86, true, 10), (87, true, 10), (88, true, 5), (92, true, 70), (94, true, 6), (97, true, 6), (99, true, 6), (101, true, 6), (102, true, 16), (116, true, 5), (117, true, 6), (118, true, 4), (119, true, 2), (120, true, 5), (121, true, 5), (122, true, 5), (124, true, 6), (126, true, 6), (128, true, 16), (129, true, 5), (134, true, 5), (135, true, 10), (138, true, 5), (140, true, 10), (141, true, 5), (144, true, 6), (146, true, 6), (147, true, 16), (149, true, 6), (152, true, 16), (154, true, 6), (155, true, 16), (158, true, 4), (159, true, 12), (167, true, 1), (168, true, 4), (170, true, 10), (171, true, 4), (172, true, 10), (173, true, 10), (177, true, 20), (178, true, 20), (182, false, 42), (186, false, 18), (187, false, 70), (188, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l7_R247J149t3_sparse63_subset r hr


end ProofLab.Erdos1011N41
