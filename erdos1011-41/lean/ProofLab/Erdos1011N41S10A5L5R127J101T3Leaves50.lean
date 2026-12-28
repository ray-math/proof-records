import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse50

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf100 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse50)
    (cert := [(0, true, 15), (2, true, 3), (3, true, 15), (4, true, 12), (5, true, 15), (6, true, 15), (7, true, 15), (8, true, 15), (9, true, 15), (12, true, 3), (15, true, 3), (19, true, 3), (23, true, 3), (24, true, 3), (25, true, 9), (26, true, 9), (27, true, 15), (32, true, 3), (36, true, 3), (40, true, 3), (41, true, 3), (42, true, 33), (46, true, 30), (47, true, 3), (48, true, 30), (49, true, 15), (50, true, 15), (52, true, 3), (53, true, 3), (54, true, 33), (58, true, 3), (59, true, 3), (60, true, 33), (64, true, 3), (65, true, 33), (66, true, 33), (68, true, 150), (70, true, 135), (72, true, 3), (76, true, 3), (80, true, 3), (81, true, 3), (82, true, 33), (87, true, 30), (88, true, 3), (89, true, 30), (90, true, 30), (92, true, 3), (93, true, 3), (94, true, 33), (99, true, 3), (100, true, 3), (101, true, 33), (106, true, 3), (108, true, 33), (109, true, 15), (110, true, 6), (111, true, 12), (113, true, 30), (114, true, 3), (115, true, 5), (116, true, 5), (117, true, 20), (118, true, 30), (120, true, 3), (121, true, 3), (123, true, 33), (127, true, 3), (128, true, 3), (129, true, 33), (133, true, 3), (134, true, 33), (135, true, 33), (137, true, 3), (138, true, 5), (139, true, 35), (140, true, 20), (141, true, 3), (142, true, 9), (143, true, 15), (144, true, 9), (145, true, 35), (146, true, 10), (147, true, 15), (148, true, 20), (149, true, 35), (150, true, 5), (151, true, 5), (152, true, 5), (153, true, 60), (154, true, 30), (156, true, 3), (157, true, 33), (158, true, 33), (160, true, 3), (161, true, 33), (162, true, 33), (164, true, 33), (165, true, 3), (166, true, 12), (167, true, 12), (168, true, 15), (171, true, 15), (174, false, 276), (176, true, 15), (177, false, 204), (178, true, 15), (179, false, 135), (180, false, 150)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse50_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf101 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(14, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse50)
    (cert := [(0, true, 16), (1, true, 6), (3, true, 8), (6, true, 14), (7, true, 14), (8, true, 14), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (27, true, 14), (28, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (33, true, 2), (34, true, 2), (35, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (42, true, 14), (43, true, 2), (44, true, 2), (45, true, 2), (46, true, 14), (48, true, 14), (50, true, 14), (51, true, 2), (54, true, 14), (55, true, 2), (56, true, 2), (57, true, 2), (60, true, 14), (61, true, 2), (62, true, 2), (63, true, 2), (65, true, 14), (66, true, 14), (67, true, 2), (69, true, 14), (70, true, 82), (71, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (83, true, 14), (84, true, 2), (85, true, 2), (86, true, 2), (87, true, 14), (89, true, 14), (90, true, 14), (91, true, 2), (95, true, 14), (96, true, 2), (97, true, 2), (98, true, 2), (102, true, 14), (103, true, 2), (104, true, 2), (105, true, 2), (107, true, 14), (109, true, 14), (112, true, 2), (113, true, 14), (115, true, 2), (116, true, 2), (117, true, 10), (118, true, 14), (119, true, 2), (122, true, 6), (123, true, 8), (124, true, 2), (125, true, 2), (126, true, 2), (129, true, 14), (130, true, 2), (131, true, 2), (132, true, 2), (134, true, 14), (135, true, 14), (136, true, 2), (138, true, 2), (139, true, 16), (140, true, 10), (142, true, 14), (145, true, 16), (146, true, 6), (147, true, 6), (149, true, 10), (150, true, 2), (152, true, 2), (153, true, 28), (154, true, 14), (155, true, 2), (157, true, 14), (158, true, 14), (159, true, 2), (161, true, 14), (162, true, 14), (163, true, 2), (164, true, 14), (166, true, 7), (167, true, 16), (168, true, 16), (169, true, 16), (170, true, 16), (171, true, 16), (172, true, 6), (173, true, 2), (174, false, 122), (176, true, 14), (177, false, 84), (178, true, 14), (179, false, 82), (180, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse50_subset r hr


end ProofLab.Erdos1011N41
