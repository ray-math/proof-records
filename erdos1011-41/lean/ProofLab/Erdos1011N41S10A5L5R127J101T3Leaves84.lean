import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse84

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf168 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], some (1 : Int), none⟩, ⟨[(628, (1 : Int))], none, some (0 : Int)⟩, ⟨[(756, (1 : Int))], none, some (0 : Int)⟩, ⟨[(884, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse84)
    (cert := [(0, true, 29), (3, true, 29), (5, true, 26), (6, true, 8), (7, true, 49), (8, true, 26), (9, true, 18), (10, true, 23), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 3), (23, true, 3), (24, true, 3), (25, true, 3), (26, true, 3), (29, true, 25), (30, true, 3), (31, true, 3), (32, true, 3), (33, true, 3), (34, true, 3), (35, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (39, true, 3), (40, true, 3), (41, true, 3), (42, true, 25), (43, true, 3), (44, true, 3), (45, true, 3), (46, true, 3), (47, true, 13), (50, true, 13), (51, true, 3), (54, true, 13), (56, true, 25), (57, true, 3), (58, true, 3), (59, true, 25), (60, true, 3), (61, true, 3), (62, true, 3), (63, true, 3), (64, true, 25), (65, true, 3), (66, true, 25), (68, true, 3), (70, true, 26), (71, true, 49), (72, true, 3), (74, true, 3), (75, true, 3), (76, true, 3), (77, true, 3), (78, true, 3), (79, true, 3), (80, true, 3), (82, true, 25), (83, true, 2), (84, true, 1), (85, true, 3), (86, true, 3), (87, true, 3), (88, true, 13), (89, true, 13), (90, true, 3), (91, true, 52), (92, true, 52), (93, true, 52), (94, true, 1), (96, true, 24), (97, true, 3), (98, true, 3), (100, true, 25), (101, true, 3), (102, true, 3), (103, true, 3), (104, true, 3), (106, true, 25), (107, true, 3), (109, true, 25), (111, true, 3), (112, true, 13), (115, true, 13), (117, true, 3), (118, true, 52), (120, true, 52), (121, true, 25), (123, true, 3), (124, true, 3), (125, true, 25), (126, true, 3), (127, true, 3), (128, true, 3), (129, true, 3), (130, true, 25), (131, true, 3), (132, true, 25), (133, true, 3), (134, true, 26), (136, true, 13), (137, true, 1), (139, true, 24), (140, true, 26), (141, true, 13), (145, true, 3), (150, true, 39), (152, true, 25), (154, true, 25), (157, true, 25), (158, true, 3), (159, true, 25), (160, true, 3), (161, true, 25), (164, true, 12), (165, true, 1), (166, true, 26), (167, true, 29), (168, true, 49), (169, true, 29), (170, true, 26), (171, true, 26), (172, true, 3), (173, false, 234), (174, false, 31), (175, true, 52), (176, true, 52), (177, false, 32), (178, true, 52), (179, false, 175), (181, true, 143), (182, true, 91), (183, true, 26), (184, true, 49)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse84_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf169 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], none, some (0 : Int)⟩, ⟨[(58, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], none, some (0 : Int)⟩, ⟨[(67, (1 : Int))], none, some (0 : Int)⟩, ⟨[(628, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse84)
    (cert := [(1, true, 36), (2, true, 36), (4, true, 36), (7, true, 36), (8, true, 36), (9, true, 36), (11, true, 18), (27, true, 36), (28, true, 18), (42, true, 54), (48, true, 54), (49, true, 54), (52, true, 36), (53, true, 18), (55, true, 36), (56, true, 18), (59, true, 54), (64, true, 54), (67, true, 54), (69, true, 342), (73, true, 162), (81, true, 54), (88, true, 54), (89, true, 54), (92, true, 54), (95, true, 54), (99, true, 54), (105, true, 54), (108, true, 18), (110, true, 36), (112, true, 6), (113, true, 48), (114, true, 40), (116, true, 14), (118, true, 18), (119, true, 36), (122, true, 54), (125, true, 54), (130, true, 54), (132, true, 54), (134, true, 44), (135, true, 56), (136, true, 8), (138, true, 54), (140, true, 8), (141, true, 22), (142, true, 8), (143, true, 8), (144, true, 62), (146, true, 26), (147, true, 62), (148, true, 18), (149, true, 108), (151, true, 54), (153, true, 54), (155, true, 18), (156, true, 36), (157, true, 54), (159, true, 54), (162, true, 54), (163, true, 27), (166, true, 36), (169, true, 36), (170, true, 36), (171, true, 36), (173, false, 504), (175, true, 36), (176, true, 36), (177, false, 18), (178, true, 36), (179, true, 36), (180, false, 162), (181, false, 342)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse84_subset r hr


end ProofLab.Erdos1011N41
