import ProofLab.Erdos1011N41S10A5L5R509J229T4Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t4_sparse0)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 9), (6, true, 8), (7, true, 16), (8, true, 1), (11, true, 14), (12, true, 13), (13, true, 14), (14, true, 2), (15, true, 3), (16, true, 2), (19, true, 8), (20, true, 8), (21, true, 1), (22, true, 1), (23, true, 1), (24, true, 1), (25, true, 1), (26, true, 1), (31, true, 16), (32, true, 1), (33, true, 8), (34, true, 1), (35, true, 1), (36, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (47, true, 1), (48, true, 1), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (53, true, 1), (55, true, 8), (56, true, 1), (57, true, 1), (58, true, 15), (59, true, 8), (60, true, 8), (61, true, 8), (63, true, 16), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (71, true, 1), (72, true, 1), (73, true, 1), (74, true, 1), (76, true, 16), (77, true, 1), (78, true, 1), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (88, true, 16), (89, true, 1), (90, true, 1), (91, true, 1), (92, true, 1), (93, true, 1), (95, true, 16), (96, true, 1), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 16), (102, true, 6), (103, true, 11), (105, true, 16), (109, true, 1), (110, true, 8), (111, true, 1), (112, true, 8), (113, true, 1), (114, true, 15), (115, true, 1), (116, true, 1), (117, true, 1), (119, true, 16), (122, true, 7), (124, true, 16), (126, true, 1), (127, true, 1), (128, true, 1), (129, true, 1), (130, true, 1), (131, true, 1), (132, true, 1), (133, true, 1), (134, true, 1), (135, true, 1), (136, true, 1), (137, true, 1), (138, true, 1), (139, true, 1), (140, true, 1), (141, true, 1), (142, true, 1), (143, true, 1), (144, true, 1), (145, true, 1), (146, true, 1), (147, true, 1), (148, true, 1), (149, true, 1), (150, true, 1), (151, true, 1), (152, true, 1), (153, true, 1), (154, true, 1), (155, true, 1), (156, true, 1), (157, true, 1), (158, true, 1), (159, true, 1), (160, true, 1), (161, true, 1), (162, true, 1), (163, true, 1), (164, true, 1), (165, true, 1), (166, true, 1), (167, true, 1), (168, true, 1), (169, true, 1), (170, true, 1), (171, true, 1), (172, true, 1), (173, true, 1), (174, true, 1), (175, true, 1), (176, true, 1), (177, true, 1), (178, true, 1), (179, true, 8), (180, true, 17), (181, true, 17), (182, true, 17), (183, true, 17), (184, true, 17), (185, true, 17), (186, true, 17), (187, true, 1), (188, true, 17), (189, true, 16), (190, true, 1), (191, false, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R509J229t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 509 229 4 ++ [⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R509J229t4_sparse0)
    (cert := [(2, true, 10), (3, true, 10), (4, true, 10), (5, true, 10), (7, true, 20), (9, true, 10), (10, true, 10), (11, true, 20), (12, true, 20), (13, true, 20), (17, true, 10), (18, true, 50), (19, true, 35), (20, true, 35), (27, true, 10), (28, true, 20), (29, true, 20), (30, true, 10), (31, true, 10), (33, true, 35), (54, true, 260), (55, true, 35), (57, true, 67), (58, true, 12), (59, true, 26), (60, true, 35), (62, true, 105), (75, true, 70), (87, true, 70), (94, true, 70), (100, true, 70), (101, true, 20), (102, true, 20), (103, true, 20), (104, true, 10), (105, true, 20), (106, true, 10), (107, true, 20), (108, true, 20), (110, true, 35), (112, true, 82), (114, true, 23), (118, true, 82), (119, true, 102), (120, true, 41), (121, true, 9), (123, true, 15), (124, true, 35), (125, true, 50), (179, true, 35), (180, true, 10), (181, true, 10), (184, true, 10), (186, true, 20), (188, true, 20), (189, true, 10), (192, false, 260)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a5l5_R509J229t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
