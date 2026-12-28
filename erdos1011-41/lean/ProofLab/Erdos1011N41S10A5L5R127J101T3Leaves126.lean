import ProofLab.Erdos1011N41S10A5L5R127J101T3Sparse126

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf252 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse126)
    (cert := [(1, true, 33), (2, true, 33), (4, true, 33), (5, true, 33), (6, true, 33), (7, true, 33), (8, true, 33), (11, true, 6), (14, true, 6), (18, true, 6), (22, true, 6), (23, true, 6), (24, true, 72), (29, true, 6), (33, true, 6), (37, true, 6), (38, true, 6), (39, true, 72), (43, true, 66), (44, true, 6), (45, true, 66), (46, true, 66), (48, true, 6), (49, true, 6), (50, true, 72), (54, true, 3), (55, true, 3), (56, true, 6), (57, true, 24), (58, true, 15), (59, true, 33), (63, true, 6), (64, true, 72), (65, true, 72), (67, true, 33), (68, true, 291), (71, true, 6), (75, true, 6), (79, true, 6), (80, true, 6), (81, true, 72), (85, true, 66), (86, true, 6), (87, true, 66), (88, true, 66), (90, true, 6), (91, true, 6), (92, true, 72), (96, true, 6), (97, true, 6), (98, true, 72), (103, true, 6), (104, true, 72), (105, true, 72), (108, true, 66), (109, true, 6), (110, true, 55), (111, true, 11), (112, true, 33), (113, true, 33), (115, true, 6), (116, true, 6), (117, true, 72), (121, true, 6), (122, true, 6), (124, true, 72), (128, true, 6), (129, true, 72), (130, true, 72), (132, true, 6), (133, true, 44), (134, true, 77), (135, true, 11), (136, true, 6), (138, true, 72), (139, true, 11), (140, true, 22), (141, true, 11), (142, true, 11), (143, true, 77), (144, true, 44), (145, true, 77), (146, true, 33), (147, true, 132), (148, true, 66), (150, true, 6), (151, true, 72), (152, true, 72), (154, true, 6), (155, true, 21), (156, true, 24), (157, true, 27), (158, true, 72), (161, true, 72), (162, true, 6), (163, true, 27), (164, true, 33), (167, true, 33), (168, true, 27), (169, true, 33), (171, true, 33), (172, false, 33), (174, false, 213), (175, false, 507), (176, false, 375), (177, false, 231), (178, true, 33), (179, false, 291)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse126_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a5l5_R127J101t3_leaf253 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 ++ [⟨[(68, (1 : Int))], none, some (0 : Int)⟩, ⟨[(14, (1 : Int))], some (1 : Int), none⟩, ⟨[(3, (1 : Int))], some (1 : Int), none⟩, ⟨[(57, (1 : Int))], some (1 : Int), none⟩, ⟨[(58, (1 : Int))], some (1 : Int), none⟩, ⟨[(59, (1 : Int))], some (1 : Int), none⟩, ⟨[(47, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(616, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a5l5_R127J101t3_sparse126)
    (cert := [(0, true, 2), (2, true, 18), (3, true, 2), (5, true, 18), (6, true, 18), (7, true, 18), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (24, true, 18), (25, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (34, true, 2), (35, true, 2), (36, true, 2), (39, true, 18), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 18), (45, true, 18), (46, true, 18), (47, true, 2), (50, true, 18), (51, true, 2), (52, true, 2), (53, true, 2), (57, true, 18), (60, true, 2), (61, true, 2), (62, true, 2), (64, true, 18), (65, true, 18), (66, true, 2), (67, true, 18), (69, true, 18), (70, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (81, true, 18), (82, true, 2), (83, true, 2), (84, true, 2), (85, true, 18), (87, true, 18), (88, true, 18), (89, true, 2), (92, true, 18), (93, true, 2), (94, true, 2), (95, true, 2), (99, true, 18), (100, true, 2), (101, true, 2), (102, true, 2), (104, true, 18), (105, true, 18), (106, true, 2), (107, true, 6), (108, true, 12), (110, true, 10), (111, true, 8), (112, true, 8), (113, true, 10), (114, true, 2), (117, true, 18), (118, true, 2), (119, true, 2), (120, true, 2), (123, true, 18), (125, true, 2), (126, true, 2), (127, true, 2), (129, true, 18), (130, true, 18), (131, true, 2), (133, true, 20), (134, true, 14), (135, true, 2), (137, true, 18), (139, true, 2), (140, true, 10), (141, true, 2), (142, true, 2), (143, true, 20), (145, true, 18), (147, true, 36), (148, true, 18), (149, true, 2), (151, true, 18), (152, true, 18), (153, true, 2), (155, true, 18), (159, true, 18), (160, true, 2), (161, true, 18), (163, true, 9), (164, true, 20), (165, true, 20), (166, true, 20), (167, true, 20), (168, true, 20), (169, true, 18), (170, true, 2), (171, true, 18), (174, false, 50), (175, false, 122), (176, false, 86), (177, false, 78), (178, true, 18), (179, true, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a5l5_R127J101t3_sparse126_subset r hr


end ProofLab.Erdos1011N41
