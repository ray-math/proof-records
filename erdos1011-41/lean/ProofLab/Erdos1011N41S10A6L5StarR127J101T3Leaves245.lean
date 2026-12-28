import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse245

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf490 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse245)
    (cert := [(0, true, 4434), (1, true, 588), (2, true, 228), (5, true, 24), (6, true, 576), (7, true, 588), (8, true, 3612), (9, true, 12), (11, true, 239), (12, true, 588), (15, true, 12), (16, true, 12), (17, true, 24), (18, true, 24), (19, true, 24), (20, true, 24), (21, true, 24), (22, true, 24), (23, true, 24), (24, true, 24), (25, true, 24), (26, true, 98), (27, true, 24), (28, true, 24), (29, true, 24), (30, true, 24), (31, true, 24), (32, true, 24), (33, true, 24), (34, true, 24), (35, true, 24), (36, true, 24), (37, true, 98), (38, true, 24), (39, true, 24), (40, true, 24), (42, true, 588), (44, true, 588), (47, true, 192), (48, true, 396), (49, true, 24), (50, true, 98), (51, true, 24), (52, true, 24), (53, true, 24), (54, true, 98), (55, true, 24), (56, true, 24), (57, true, 24), (58, true, 98), (59, true, 98), (60, true, 294), (61, true, 392), (64, true, 24), (65, true, 24), (66, true, 24), (67, true, 24), (68, true, 4410), (69, true, 4410), (70, true, 3822), (71, true, 588), (72, true, 2064), (73, true, 24), (74, true, 6636), (75, true, 3024), (76, true, 3024), (78, true, 24), (79, true, 24), (80, true, 98), (81, true, 24), (82, true, 24), (83, true, 24), (85, true, 564), (86, true, 24), (88, true, 588), (89, true, 588), (90, true, 588), (92, true, 24), (93, true, 98), (94, true, 24), (95, true, 24), (96, true, 24), (97, true, 98), (98, true, 24), (99, true, 24), (100, true, 24), (101, true, 98), (102, true, 98), (103, true, 686), (105, true, 24), (106, true, 24), (107, true, 24), (109, true, 588), (112, true, 588), (114, true, 588), (116, true, 24), (117, true, 98), (118, true, 24), (119, true, 24), (120, true, 24), (121, true, 98), (122, true, 24), (123, true, 24), (124, true, 24), (125, true, 98), (126, true, 98), (128, true, 686), (130, true, 24), (131, true, 24), (132, true, 24), (133, true, 564), (135, true, 612), (136, true, 98), (137, true, 612), (138, true, 516), (139, true, 48), (141, true, 48), (142, true, 24), (143, true, 24), (144, true, 468), (145, true, 24), (146, true, 1176), (148, true, 588), (150, true, 24), (151, true, 98), (152, true, 98), (153, true, 686), (156, true, 24), (157, true, 24), (158, true, 24), (159, true, 98), (160, true, 98), (161, true, 686), (163, true, 24), (164, true, 24), (165, true, 24), (166, true, 98), (167, true, 686), (170, true, 196), (171, true, 141), (172, true, 349), (174, true, 24), (175, true, 49), (176, true, 245), (177, true, 4434), (178, true, 384), (179, true, 4434), (180, true, 612), (181, true, 612), (182, true, 588), (183, true, 24), (184, true, 8820), (185, true, 2652), (186, false, 3822), (187, true, 6636), (188, false, 24), (189, false, 24), (190, false, 3024), (191, false, 3048), (192, true, 588)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse245_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf491 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(740, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse245)
    (cert := [(0, true, 12), (2, true, 12), (3, true, 12), (4, true, 12), (5, true, 12), (6, true, 12), (7, true, 12), (8, true, 12), (10, true, 10), (13, true, 12), (14, true, 12), (41, true, 12), (42, true, 6), (43, true, 4), (44, true, 12), (45, true, 2), (46, true, 8), (47, true, 12), (48, true, 10), (61, true, 2), (62, true, 12), (63, true, 8), (68, true, 12), (69, true, 12), (71, true, 12), (77, true, 12), (84, true, 360), (87, true, 22), (89, true, 22), (91, true, 22), (104, true, 22), (108, true, 6), (109, true, 12), (110, true, 4), (111, true, 10), (112, true, 12), (113, true, 2), (114, true, 12), (115, true, 8), (127, true, 10), (129, true, 12), (134, true, 44), (140, true, 44), (145, true, 22), (147, true, 44), (149, true, 22), (154, true, 12), (155, true, 10), (162, true, 22), (168, true, 4), (169, true, 18), (173, true, 22), (176, true, 11), (177, true, 12), (179, true, 12), (180, true, 12), (181, true, 12), (184, true, 24), (185, true, 12), (191, true, 12), (193, false, 360)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse245_subset r hr


end ProofLab.Erdos1011N41
