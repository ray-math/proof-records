import ProofLab.Erdos1011N41S10A5L7R503J149T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse4)
    (cert := [(0, true, 10), (2, true, 10), (3, true, 5), (4, true, 5), (5, true, 10), (7, true, 5), (9, true, 5), (11, true, 5), (12, true, 5), (13, true, 5), (19, true, 5), (21, true, 5), (22, true, 10), (24, true, 5), (27, true, 10), (29, true, 5), (30, true, 10), (33, true, 5), (35, true, 5), (36, true, 5), (47, true, 5), (71, true, 10), (72, true, 35), (74, true, 10), (76, true, 15), (78, true, 10), (79, true, 5), (82, true, 5), (83, true, 5), (84, true, 5), (86, true, 10), (88, true, 5), (89, true, 6), (90, true, 3), (91, true, 6), (92, true, 5), (93, true, 5), (98, true, 10), (108, true, 5), (111, true, 6), (112, true, 3), (113, true, 6), (115, true, 10), (121, true, 10), (125, true, 5), (128, true, 1), (129, true, 11), (130, true, 5), (147, true, 5), (152, true, 10), (207, true, 10), (209, true, 10), (211, true, 10), (212, false, 40)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l7_R503J149t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 71 21 0 503 149 2 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l7_R503J149t2_sparse4)
    (cert := [(0, true, 910), (1, true, 90), (4, true, 566), (5, true, 534), (6, true, 286), (8, true, 686), (10, true, 104), (11, true, 130), (12, true, 372), (13, true, 268), (14, true, 328), (15, true, 634), (16, true, 52), (17, true, 24), (18, true, 962), (20, true, 230), (22, true, 794), (23, true, 954), (25, true, 618), (26, true, 106), (27, true, 898), (28, true, 164), (30, true, 846), (31, true, 798), (32, true, 20), (33, true, 8), (34, true, 52), (35, true, 8), (36, true, 8), (37, true, 64), (38, true, 52), (39, true, 52), (40, true, 52), (41, true, 52), (42, true, 64), (43, true, 64), (44, true, 64), (45, true, 64), (46, true, 52), (47, true, 8), (48, true, 52), (49, true, 52), (50, true, 52), (51, true, 64), (52, true, 64), (53, true, 64), (54, true, 64), (55, true, 52), (56, true, 52), (57, true, 52), (58, true, 52), (59, true, 52), (60, true, 52), (61, true, 52), (62, true, 52), (63, true, 64), (64, true, 64), (65, true, 64), (66, true, 64), (67, true, 64), (68, true, 64), (69, true, 64), (70, true, 64), (71, true, 846), (73, true, 910), (74, true, 866), (75, true, 52), (77, true, 874), (78, true, 866), (79, true, 8), (80, true, 20), (81, true, 52), (84, true, 874), (85, true, 52), (87, true, 16), (88, true, 898), (89, true, 838), (90, true, 36), (92, true, 16), (94, true, 32), (95, true, 32), (96, true, 84), (97, true, 32), (98, true, 866), (99, true, 52), (100, true, 52), (101, true, 32), (102, true, 84), (103, true, 32), (104, true, 32), (105, true, 64), (106, true, 64), (107, true, 32), (108, true, 8), (109, true, 20), (110, true, 52), (113, true, 874), (114, true, 52), (116, true, 16), (117, true, 52), (118, true, 52), (119, true, 20), (120, true, 52), (122, true, 4), (123, true, 12), (124, true, 52), (126, true, 8), (127, true, 32), (129, true, 16), (130, true, 8), (131, true, 32), (132, true, 32), (133, true, 32), (134, true, 52), (135, true, 52), (136, true, 32), (137, true, 84), (138, true, 32), (139, true, 52), (140, true, 52), (141, true, 32), (142, true, 32), (143, true, 32), (144, true, 32), (145, true, 64), (146, true, 32), (147, true, 8), (148, true, 425), (149, true, 910), (150, true, 832), (151, true, 962), (152, true, 846), (153, true, 20), (154, true, 32), (155, true, 32), (156, true, 32), (157, true, 64), (158, true, 64), (159, true, 32), (160, true, 32), (161, true, 64), (162, true, 64), (163, true, 32), (164, true, 32), (165, true, 32), (166, true, 32), (167, true, 32), (168, true, 64), (169, true, 32), (170, true, 32), (171, true, 32), (172, true, 32), (173, true, 64), (174, true, 32), (175, true, 32), (176, true, 64), (177, true, 64), (178, true, 32), (179, true, 32), (180, true, 32), (181, true, 32), (182, true, 32), (183, true, 32), (184, true, 32), (185, true, 32), (186, true, 32), (187, true, 32), (188, true, 32), (189, true, 32), (190, true, 32), (191, true, 32), (192, true, 64), (193, true, 32), (194, true, 32), (195, true, 32), (196, true, 32), (197, true, 32), (198, true, 32), (199, true, 32), (200, true, 64), (201, true, 32), (202, true, 32), (203, true, 32), (204, true, 32), (205, true, 32), (207, true, 846), (209, true, 866), (210, true, 890), (211, true, 866), (212, true, 902)])
    (bcert := [(1636, false, 32), (1637, false, 32), (1638, false, 32), (1640, false, 32), (1652, false, 32), (1656, false, 32), (1668, false, 32), (1670, false, 32), (1700, false, 32), (1702, false, 32), (1764, false, 32), (1768, false, 32), (1780, false, 32), (1784, false, 32), (1892, false, 32), (1894, false, 32), (1924, false, 32), (1926, false, 32), (1956, false, 32), (1958, false, 32)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l7_R503J149t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
