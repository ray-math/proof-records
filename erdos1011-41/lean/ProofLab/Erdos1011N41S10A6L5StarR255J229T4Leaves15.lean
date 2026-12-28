import ProofLab.Erdos1011N41S10A6L5StarR255J229T4Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse15)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (3, true, 10), (4, true, 10), (6, true, 10), (7, true, 10), (8, true, 10), (9, true, 10), (18, true, 5), (19, true, 5), (22, true, 5), (57, true, 10), (62, true, 10), (67, true, 10), (68, true, 10), (69, true, 10), (70, true, 10), (71, true, 5), (72, true, 20), (74, true, 5), (77, true, 5), (112, true, 10), (118, true, 6), (119, true, 6), (120, true, 3), (121, true, 6), (122, true, 6), (123, true, 3), (125, true, 1), (126, true, 11), (128, true, 5), (129, true, 5), (130, true, 5), (131, true, 10), (143, true, 10), (155, true, 10), (162, true, 10), (168, true, 10), (170, true, 10), (174, true, 5), (178, true, 10), (179, true, 10), (180, true, 10), (181, true, 10), (182, true, 10), (183, true, 10), (188, true, 40), (190, true, 10), (191, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse15_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R255J229t4_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 ++ [⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(600, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1464, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R255J229t4_sparse15)
    (cert := [(0, true, 920), (5, true, 920), (6, true, 1700), (10, true, 850), (11, true, 70), (12, true, 70), (13, true, 70), (14, true, 70), (15, true, 70), (16, true, 70), (17, true, 70), (18, true, 548), (19, true, 548), (20, true, 70), (21, true, 246), (22, true, 548), (23, true, 246), (24, true, 70), (25, true, 70), (26, true, 70), (27, true, 70), (28, true, 70), (29, true, 70), (30, true, 70), (31, true, 70), (32, true, 70), (33, true, 70), (34, true, 70), (35, true, 70), (36, true, 70), (37, true, 70), (38, true, 70), (39, true, 70), (40, true, 70), (41, true, 70), (42, true, 70), (43, true, 70), (44, true, 70), (45, true, 70), (46, true, 70), (47, true, 70), (48, true, 70), (49, true, 70), (50, true, 70), (51, true, 70), (52, true, 70), (53, true, 70), (54, true, 10), (55, true, 50), (56, true, 10), (57, true, 850), (58, true, 70), (59, true, 70), (60, true, 70), (61, true, 70), (62, true, 1700), (63, true, 1700), (64, true, 1700), (65, true, 1700), (66, true, 1222), (67, true, 1700), (68, true, 1700), (69, true, 1700), (70, true, 850), (71, true, 548), (73, true, 1700), (74, true, 548), (75, true, 70), (76, true, 246), (77, true, 3730), (78, true, 2382), (79, true, 70), (80, true, 70), (81, true, 70), (82, true, 70), (83, true, 70), (84, true, 70), (85, true, 70), (86, true, 70), (87, true, 70), (88, true, 70), (89, true, 70), (90, true, 70), (91, true, 70), (92, true, 70), (93, true, 70), (94, true, 70), (95, true, 70), (96, true, 70), (97, true, 70), (98, true, 70), (99, true, 70), (100, true, 70), (101, true, 20), (102, true, 40), (103, true, 10), (104, true, 70), (105, true, 70), (106, true, 70), (107, true, 70), (108, true, 70), (109, true, 70), (110, true, 70), (111, true, 70), (112, true, 850), (113, true, 70), (114, true, 70), (115, true, 30), (116, true, 40), (117, true, 70), (118, true, 56), (119, true, 1342), (121, true, 302), (122, true, 302), (123, true, 794), (124, true, 70), (127, true, 1096), (129, true, 422), (130, true, 976), (131, true, 1096), (132, true, 70), (133, true, 70), (134, true, 70), (135, true, 70), (136, true, 70), (137, true, 70), (138, true, 70), (139, true, 70), (140, true, 70), (141, true, 70), (142, true, 70), (144, true, 850), (145, true, 70), (146, true, 70), (147, true, 70), (148, true, 70), (149, true, 70), (150, true, 70), (151, true, 70), (152, true, 70), (153, true, 70), (154, true, 70), (156, true, 850), (157, true, 70), (158, true, 70), (159, true, 70), (160, true, 70), (161, true, 70), (162, true, 850), (163, true, 70), (164, true, 60), (165, true, 10), (166, true, 70), (167, true, 70), (168, true, 850), (169, true, 70), (171, true, 850), (172, true, 70), (173, true, 123), (174, true, 302), (175, true, 920), (176, true, 920), (177, true, 920), (178, true, 1770), (179, true, 1770), (180, true, 1770), (181, true, 1770), (182, true, 1770), (183, true, 1770), (184, true, 850), (185, true, 70), (186, true, 3182), (187, false, 2628), (188, true, 13122), (190, true, 850), (191, true, 1700)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R255J229t4_sparse15_subset r hr


end ProofLab.Erdos1011N41
