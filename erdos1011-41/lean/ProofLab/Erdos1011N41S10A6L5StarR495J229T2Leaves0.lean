import ProofLab.Erdos1011N41S10A6L5StarR495J229T2Sparse0

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t2_sparse0)
    (cert := [(1, true, 55), (3, true, 55), (6, true, 40), (7, true, 5), (9, true, 55), (10, true, 45), (11, true, 55), (12, true, 50), (13, true, 10), (14, true, 55), (15, true, 55), (16, true, 55), (17, true, 35), (19, true, 35), (20, true, 10), (22, true, 20), (23, true, 45), (24, true, 45), (37, true, 15), (38, true, 40), (41, true, 55), (44, true, 45), (77, true, 10), (81, true, 10), (83, true, 45), (84, true, 630), (87, true, 45), (89, true, 52), (90, true, 52), (91, true, 31), (103, true, 55), (107, true, 55), (115, true, 55), (119, true, 55), (122, true, 55), (126, true, 55), (127, true, 55), (128, true, 55), (130, true, 145), (132, true, 10), (135, true, 45), (136, true, 10), (137, true, 10), (138, true, 145), (143, true, 45), (146, true, 52), (147, true, 66), (148, true, 17), (149, true, 42), (150, true, 97), (151, true, 35), (163, true, 10), (168, true, 10), (175, true, 10), (180, true, 10), (182, true, 10), (187, true, 10), (188, true, 10), (190, true, 5), (191, true, 5), (193, true, 10), (194, true, 10), (195, true, 35), (198, true, 55), (200, true, 55), (201, true, 10), (202, true, 15), (203, true, 55), (205, true, 55), (206, true, 55), (210, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R495J229t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 495 229 2 ++ [⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R495J229t2_sparse0)
    (cert := [(0, true, 441), (1, true, 194), (2, true, 289), (3, true, 270), (4, true, 33), (5, true, 123), (7, true, 14), (8, true, 225), (9, true, 436), (11, true, 436), (12, true, 422), (14, true, 346), (15, true, 327), (16, true, 365), (18, true, 308), (19, true, 19), (21, true, 270), (22, true, 403), (23, true, 114), (24, true, 211), (25, true, 14), (26, true, 19), (27, true, 14), (28, true, 19), (29, true, 14), (30, true, 19), (31, true, 14), (32, true, 19), (33, true, 14), (34, true, 19), (35, true, 14), (36, true, 19), (39, true, 14), (40, true, 19), (42, true, 14), (43, true, 19), (44, true, 211), (45, true, 14), (46, true, 14), (47, true, 19), (48, true, 33), (49, true, 19), (50, true, 14), (51, true, 14), (52, true, 19), (53, true, 33), (54, true, 19), (55, true, 14), (56, true, 14), (57, true, 19), (58, true, 33), (59, true, 19), (60, true, 14), (61, true, 14), (62, true, 19), (63, true, 19), (64, true, 14), (65, true, 19), (66, true, 14), (67, true, 14), (68, true, 19), (69, true, 33), (70, true, 19), (71, true, 14), (72, true, 14), (73, true, 19), (74, true, 33), (75, true, 19), (76, true, 14), (77, true, 14), (78, true, 19), (79, true, 33), (80, true, 19), (82, true, 1221), (83, true, 211), (85, true, 422), (86, true, 14), (87, true, 211), (88, true, 19), (89, true, 230), (90, true, 121), (91, true, 282), (92, true, 14), (93, true, 14), (94, true, 33), (95, true, 19), (96, true, 14), (97, true, 14), (98, true, 19), (99, true, 33), (100, true, 19), (101, true, 14), (102, true, 14), (104, true, 19), (105, true, 33), (106, true, 19), (108, true, 14), (109, true, 14), (110, true, 19), (111, true, 33), (112, true, 19), (113, true, 14), (114, true, 14), (116, true, 19), (117, true, 33), (118, true, 19), (120, true, 14), (121, true, 14), (123, true, 19), (124, true, 33), (125, true, 19), (127, true, 14), (129, true, 436), (131, true, 19), (133, true, 33), (134, true, 19), (139, true, 90), (140, true, 109), (141, true, 71), (142, true, 152), (143, true, 211), (144, true, 14), (145, true, 19), (146, true, 230), (147, true, 159), (148, true, 244), (150, true, 422), (152, true, 14), (153, true, 14), (154, true, 19), (155, true, 33), (156, true, 19), (157, true, 14), (158, true, 14), (159, true, 19), (160, true, 33), (161, true, 19), (162, true, 14), (164, true, 14), (165, true, 19), (166, true, 33), (167, true, 19), (169, true, 14), (170, true, 14), (171, true, 19), (172, true, 33), (173, true, 19), (174, true, 14), (176, true, 14), (177, true, 19), (178, true, 33), (179, true, 19), (181, true, 14), (183, true, 14), (184, true, 19), (185, true, 33), (186, true, 19), (189, true, 14), (192, true, 19), (196, true, 211), (197, true, 247), (198, true, 152), (199, true, 171), (200, true, 455), (201, true, 455), (202, true, 455), (203, true, 455), (204, true, 455), (205, true, 455), (206, true, 422), (207, true, 19), (208, true, 14), (209, false, 19), (210, true, 422), (211, false, 1221)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s10a6l5star_R495J229t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
