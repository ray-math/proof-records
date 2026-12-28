import ProofLab.Erdos1011N41S10A5L5R255J229T6Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t6_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t6_sparse0)
    (cert := [(0, true, 3420), (2, true, 1380), (6, true, 1440), (7, true, 1440), (8, true, 720), (9, true, 4620), (10, true, 3180), (11, true, 3180), (12, true, 3900), (13, true, 1100), (14, true, 180), (15, true, 180), (16, true, 180), (17, true, 180), (18, true, 180), (19, true, 120), (20, true, 60), (21, true, 2310), (22, true, 180), (23, true, 2860), (24, true, 2860), (25, true, 180), (26, true, 2860), (27, true, 180), (28, true, 180), (29, true, 180), (30, true, 180), (31, true, 180), (32, true, 180), (33, true, 180), (34, true, 180), (35, true, 180), (36, true, 180), (37, true, 180), (38, true, 2310), (40, true, 180), (41, true, 180), (42, true, 180), (43, true, 180), (44, true, 180), (45, true, 180), (46, true, 180), (47, true, 180), (48, true, 180), (49, true, 120), (50, true, 60), (51, true, 2310), (53, true, 180), (54, true, 180), (55, true, 180), (56, true, 180), (57, true, 180), (59, true, 2310), (61, true, 180), (62, true, 180), (63, true, 180), (64, true, 180), (67, true, 2310), (68, true, 180), (69, true, 2310), (71, true, 180), (72, true, 2860), (73, true, 2860), (74, true, 180), (75, true, 2860), (76, true, 4700), (77, true, 180), (78, true, 180), (79, true, 180), (80, true, 180), (81, true, 180), (83, true, 180), (84, true, 180), (85, true, 180), (86, true, 180), (87, true, 180), (88, true, 180), (89, true, 2310), (91, true, 180), (92, true, 180), (93, true, 180), (94, true, 180), (95, true, 180), (96, true, 180), (97, true, 180), (98, true, 180), (99, true, 180), (100, true, 180), (102, true, 2310), (103, true, 180), (104, true, 180), (105, true, 180), (106, true, 180), (107, true, 180), (108, true, 2310), (110, true, 180), (111, true, 180), (112, true, 180), (113, true, 180), (114, true, 2310), (115, true, 180), (116, true, 2310), (118, true, 180), (119, true, 1148), (120, true, 6768), (121, true, 664), (122, true, 2068), (123, true, 2068), (124, true, 4444), (125, true, 180), (126, true, 308), (127, true, 5108), (128, true, 920), (129, true, 1940), (130, true, 6640), (133, true, 5720), (134, true, 180), (137, true, 2310), (139, true, 180), (140, true, 180), (141, true, 180), (142, true, 180), (143, true, 180), (144, true, 2310), (146, true, 180), (147, true, 180), (148, true, 180), (149, true, 180), (150, true, 2310), (152, true, 180), (153, true, 2310), (155, true, 180), (156, true, 180), (157, true, 2310), (158, true, 180), (159, true, 180), (160, true, 180), (161, true, 180), (163, true, 2310), (164, true, 180), (167, true, 2310), (168, true, 180), (169, true, 2310), (171, true, 180), (172, true, 2310), (174, true, 180), (175, true, 2310), (176, true, 1155), (177, true, 1705), (178, true, 4800), (179, true, 4800), (180, true, 4800), (181, true, 4800), (182, true, 4800), (183, true, 4800), (184, true, 4800), (185, true, 4800), (186, true, 2490), (187, true, 4620), (188, true, 180), (189, false, 4700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R255J229t6_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 255 229 6 ++ [⟨[(630, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R255J229t6_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (3, true, 20), (4, true, 20), (5, true, 20), (9, true, 20), (10, true, 20), (11, true, 20), (12, true, 20), (21, true, 18), (23, true, 10), (24, true, 10), (26, true, 10), (39, true, 18), (52, true, 18), (58, true, 14), (60, true, 4), (65, true, 16), (66, true, 2), (69, true, 2), (70, true, 16), (72, true, 10), (73, true, 10), (75, true, 10), (82, true, 160), (90, true, 18), (101, true, 18), (109, true, 18), (114, true, 18), (117, true, 18), (119, true, 12), (120, true, 12), (121, true, 6), (122, true, 10), (123, true, 10), (124, true, 10), (127, true, 20), (129, true, 12), (130, true, 12), (131, true, 6), (132, true, 2), (133, true, 22), (135, true, 6), (136, true, 4), (137, true, 4), (138, true, 4), (145, true, 18), (151, true, 18), (154, true, 18), (157, true, 18), (162, true, 16), (163, true, 2), (165, true, 2), (166, true, 16), (170, true, 18), (173, true, 18), (175, true, 18), (176, true, 9), (177, true, 1), (178, true, 20), (180, true, 20), (182, true, 20), (184, true, 20), (185, true, 20), (186, true, 2), (190, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R255J229t6_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
