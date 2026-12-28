import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse157

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf314 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse157)
    (cert := [(0, true, 8), (1, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (6, true, 72), (8, true, 2), (9, true, 6), (10, true, 4), (11, true, 8), (23, true, 8), (35, true, 8), (39, true, 8), (40, true, 2), (41, true, 4), (42, true, 8), (43, true, 2), (44, true, 4), (45, true, 6), (46, true, 8), (48, true, 8), (53, true, 8), (58, true, 8), (60, true, 8), (62, true, 22), (69, true, 182), (70, true, 8), (71, true, 72), (72, true, 190), (76, true, 100), (77, true, 136), (78, true, 64), (79, true, 64), (82, true, 8), (86, true, 92), (92, true, 14), (94, true, 14), (95, true, 14), (97, true, 8), (101, true, 8), (105, true, 8), (107, true, 8), (108, true, 22), (112, true, 6), (113, true, 8), (115, true, 6), (117, true, 8), (118, true, 14), (120, true, 8), (124, true, 8), (128, true, 8), (129, true, 8), (130, true, 22), (137, true, 28), (138, true, 8), (140, true, 28), (143, true, 14), (144, true, 28), (145, true, 14), (147, true, 8), (149, true, 8), (150, true, 22), (154, true, 8), (156, true, 8), (157, true, 22), (161, true, 4), (162, true, 4), (163, true, 22), (167, true, 22), (169, true, 4), (170, true, 3), (171, true, 8), (173, true, 190), (174, true, 8), (175, true, 8), (176, true, 8), (178, false, 182), (180, true, 270), (181, true, 236), (182, false, 64), (183, false, 64), (184, false, 92)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse157_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf315 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse157)
    (cert := [(0, true, 612), (1, true, 588), (2, true, 228), (3, true, 24), (4, true, 576), (5, true, 588), (6, true, 3300), (7, true, 12), (10, true, 490), (11, true, 337), (12, true, 12), (13, true, 12), (14, true, 24), (15, true, 24), (16, true, 24), (17, true, 24), (18, true, 24), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 24), (24, true, 98), (25, true, 24), (26, true, 24), (27, true, 24), (28, true, 24), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 24), (35, true, 98), (36, true, 24), (37, true, 24), (38, true, 24), (41, true, 588), (42, true, 24), (43, true, 564), (45, true, 396), (46, true, 192), (47, true, 24), (49, true, 98), (50, true, 24), (51, true, 24), (52, true, 24), (54, true, 98), (55, true, 24), (56, true, 24), (57, true, 24), (59, true, 98), (61, true, 98), (63, true, 392), (64, true, 294), (65, true, 24), (66, true, 24), (67, true, 24), (68, true, 24), (69, true, 4182), (70, true, 588), (71, true, 1140), (72, true, 4770), (73, true, 24), (74, true, 24), (75, true, 24), (77, true, 6012), (78, true, 2712), (79, true, 2712), (80, true, 24), (81, true, 24), (82, true, 98), (83, true, 24), (84, true, 24), (85, true, 24), (87, true, 588), (88, true, 588), (89, true, 612), (90, true, 72), (91, true, 516), (93, true, 588), (95, true, 588), (96, true, 24), (97, true, 98), (98, true, 24), (99, true, 24), (100, true, 24), (101, true, 98), (102, true, 24), (103, true, 24), (104, true, 24), (106, true, 98), (107, true, 98), (108, true, 686), (109, true, 24), (110, true, 24), (111, true, 24), (113, true, 96), (114, true, 492), (115, true, 48), (116, true, 540), (118, true, 588), (119, true, 24), (120, true, 98), (121, true, 24), (122, true, 24), (123, true, 24), (124, true, 98), (125, true, 24), (126, true, 24), (127, true, 24), (128, true, 98), (129, true, 98), (130, true, 686), (131, true, 24), (132, true, 24), (133, true, 24), (134, true, 540), (135, true, 612), (136, true, 24), (138, true, 98), (139, true, 1056), (141, true, 120), (142, true, 588), (144, true, 1176), (145, true, 588), (146, true, 24), (148, true, 98), (149, true, 98), (150, true, 686), (151, true, 24), (152, true, 24), (153, true, 24), (155, true, 98), (156, true, 98), (157, true, 686), (158, true, 24), (159, true, 24), (160, true, 24), (162, true, 98), (164, true, 294), (165, true, 239), (166, true, 153), (167, true, 686), (168, true, 24), (169, true, 49), (170, true, 245), (171, true, 612), (172, true, 384), (173, true, 4794), (174, true, 612), (175, true, 612), (176, true, 588), (177, true, 24), (178, false, 4182), (180, true, 6498), (181, true, 6012), (182, false, 2712), (183, false, 2736), (184, true, 1788)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse157_subset r hr


end ProofLab.Erdos1011N41
