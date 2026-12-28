import ProofLab.Erdos1011N41S10A5L5R127J101T4Sparse358

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf716 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(614, (1 : Int))], none, some (0 : Int)⟩, ⟨[(620, (1 : Int))], none, some (0 : Int)⟩, ⟨[(740, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse358)
    (cert := [(0, true, 28), (1, true, 28), (2, true, 10), (3, true, 8), (4, true, 26), (5, true, 16), (6, true, 18), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 26), (23, true, 2), (24, true, 2), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 26), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 2), (44, true, 13), (45, true, 13), (46, true, 2), (47, true, 13), (48, true, 2), (49, true, 26), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 26), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 26), (61, true, 2), (62, true, 26), (63, true, 2), (64, true, 33), (65, true, 26), (66, true, 2), (67, true, 2), (68, true, 42), (69, true, 14), (70, true, 252), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 146), (77, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 2), (82, true, 2), (83, true, 26), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 2), (88, true, 28), (89, true, 26), (90, true, 28), (91, true, 13), (92, true, 13), (93, true, 2), (94, true, 28), (95, true, 2), (96, true, 26), (97, true, 2), (98, true, 2), (99, true, 2), (100, true, 2), (101, true, 2), (102, true, 26), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 2), (107, true, 26), (108, true, 2), (109, true, 26), (110, true, 2), (111, true, 13), (112, true, 13), (113, true, 2), (114, true, 13), (115, true, 2), (116, true, 26), (117, true, 2), (118, true, 2), (119, true, 2), (120, true, 2), (121, true, 2), (122, true, 26), (123, true, 2), (124, true, 2), (125, true, 2), (126, true, 2), (127, true, 26), (128, true, 2), (129, true, 26), (130, true, 2), (131, true, 13), (132, true, 13), (133, true, 7), (134, true, 6), (135, true, 26), (136, true, 26), (137, true, 13), (138, true, 2), (139, true, 15), (140, true, 9), (141, true, 15), (145, true, 26), (146, true, 2), (147, true, 26), (148, true, 2), (149, true, 26), (150, true, 2), (151, true, 26), (152, true, 2), (153, true, 26), (154, true, 13), (155, true, 28), (156, true, 28), (157, true, 28), (158, true, 28), (159, true, 28), (160, true, 26), (161, true, 2), (164, false, 4), (166, true, 26), (167, false, 252), (168, false, 146), (169, false, 14), (173, true, 42), (174, true, 33), (175, true, 2), (176, true, 28), (177, true, 15), (178, true, 54)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse358_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t4_leaf717 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 ++ [⟨[(596, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(621, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩, ⟨[(644, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(630, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(1014, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t4_sparse358)
    (cert := [(69, true, 1), (142, true, 1), (143, true, 1), (144, true, 1), (169, false, 1), (172, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t4_sparse358_subset r hr


end ProofLab.Erdos1011N41
