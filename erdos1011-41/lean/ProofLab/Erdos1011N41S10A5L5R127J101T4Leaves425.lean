import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse425

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf850 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(717, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse425)
    (cert := [(0, true, 20), (2, true, 6), (3, true, 20), (4, true, 20), (5, true, 4), (7, true, 20), (9, true, 20), (10, true, 10), (12, true, 20), (23, true, 2), (24, true, 5), (29, true, 2), (30, true, 5), (32, true, 10), (35, true, 10), (37, true, 10), (39, true, 7), (41, true, 7), (45, true, 7), (47, true, 6), (48, true, 1), (60, true, 20), (61, true, 20), (62, true, 20), (63, true, 20), (64, true, 20), (79, true, 7), (81, true, 20), (82, true, 20), (83, true, 13), (87, true, 10), (90, true, 10), (92, true, 10), (97, true, 7), (103, true, 7), (108, true, 7), (110, true, 7), (112, true, 10), (116, true, 10), (118, true, 10), (124, true, 7), (129, true, 7), (134, true, 7), (136, true, 7), (139, true, 10), (140, true, 20), (142, true, 7), (144, true, 20), (145, true, 10), (147, true, 10), (148, true, 10), (150, true, 10), (152, true, 7), (155, true, 1), (157, true, 6), (158, true, 6), (160, true, 1), (162, true, 7), (163, true, 7), (166, true, 7), (167, true, 3), (168, true, 20), (169, true, 20), (170, true, 20), (172, true, 20), (173, true, 20), (177, true, 60), (178, true, 20), (179, true, 53), (180, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse425_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf851 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse425)
    (cert := [(0, true, 17), (1, true, 14), (3, true, 17), (6, true, 3), (8, true, 14), (9, true, 28), (11, true, 10), (13, true, 14), (14, true, 3), (15, true, 2), (16, true, 1), (17, true, 2), (18, true, 1), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 14), (25, true, 3), (26, true, 3), (27, true, 3), (28, true, 3), (29, true, 14), (31, true, 3), (33, true, 7), (34, true, 7), (36, true, 3), (37, true, 7), (38, true, 14), (40, true, 3), (42, true, 14), (43, true, 3), (44, true, 14), (46, true, 14), (49, true, 31), (50, true, 17), (51, true, 24), (52, true, 31), (53, true, 31), (54, true, 31), (55, true, 31), (56, true, 31), (57, true, 31), (58, true, 100), (59, true, 244), (65, true, 3), (66, true, 3), (67, true, 3), (68, true, 3), (69, true, 3), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 17), (80, true, 3), (84, true, 3), (85, true, 3), (86, true, 7), (88, true, 3), (89, true, 3), (90, true, 7), (91, true, 3), (93, true, 7), (94, true, 3), (95, true, 3), (96, true, 3), (98, true, 17), (99, true, 3), (100, true, 3), (101, true, 3), (102, true, 3), (104, true, 17), (105, true, 3), (106, true, 3), (107, true, 17), (109, true, 17), (111, true, 3), (112, true, 7), (113, true, 3), (114, true, 3), (115, true, 7), (117, true, 3), (119, true, 7), (120, true, 3), (121, true, 3), (122, true, 3), (123, true, 17), (125, true, 3), (126, true, 3), (127, true, 3), (128, true, 3), (130, true, 17), (131, true, 3), (132, true, 3), (133, true, 17), (135, true, 17), (137, true, 3), (138, true, 14), (140, true, 7), (141, true, 3), (143, true, 17), (144, true, 7), (145, true, 14), (146, true, 3), (149, true, 7), (150, true, 14), (151, true, 3), (153, true, 9), (154, true, 8), (156, true, 17), (159, true, 17), (161, true, 17), (164, true, 14), (165, true, 7), (169, true, 14), (170, true, 28), (171, true, 28), (172, true, 31), (173, true, 14), (174, true, 3), (175, true, 258), (176, false, 100), (177, false, 244)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse425_subset r hr


end ProofLab.Erdos1011N41
