import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse117

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf234 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse117)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (30, true, 2), (43, true, 2), (48, true, 1), (49, true, 1), (50, true, 1), (53, true, 2), (58, true, 2), (60, true, 2), (62, true, 2), (63, true, 4), (72, true, 42), (76, true, 64), (77, true, 2), (80, true, 2), (85, true, 2), (86, true, 22), (87, true, 1), (88, true, 20), (91, true, 1), (92, true, 1), (95, true, 2), (100, true, 2), (102, true, 2), (104, true, 2), (105, true, 4), (110, true, 2), (111, true, 2), (112, true, 2), (113, true, 1), (114, true, 1), (115, true, 1), (118, true, 2), (123, true, 2), (125, true, 2), (127, true, 2), (128, true, 4), (134, true, 2), (135, true, 1), (136, true, 2), (137, true, 1), (138, true, 1), (139, true, 1), (140, true, 1), (141, true, 2), (143, true, 2), (145, true, 2), (146, true, 4), (151, true, 2), (152, true, 2), (153, true, 4), (156, true, 2), (157, true, 4), (159, true, 4), (161, true, 1), (165, true, 44), (166, true, 2), (167, true, 2), (170, false, 42), (176, true, 66), (178, true, 24), (179, true, 6), (180, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse117_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf235 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(685, (1 : Int))], some (1 : Int), none⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse117)
    (cert := [(0, true, 46), (5, true, 50), (6, true, 8), (7, true, 50), (8, true, 42), (9, true, 46), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 2), (25, true, 2), (26, true, 4), (27, true, 2), (28, true, 2), (29, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (34, true, 4), (35, true, 4), (36, true, 4), (37, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (42, true, 4), (44, true, 4), (45, true, 4), (46, true, 4), (47, true, 4), (48, true, 23), (49, true, 23), (50, true, 23), (51, true, 4), (52, true, 4), (54, true, 4), (55, true, 4), (56, true, 4), (57, true, 4), (59, true, 4), (61, true, 4), (64, true, 16), (65, true, 30), (66, true, 4), (67, true, 4), (68, true, 4), (69, true, 4), (70, true, 4), (71, true, 4), (72, true, 464), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 510), (77, true, 50), (78, true, 4), (79, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 50), (87, true, 23), (89, true, 46), (90, true, 50), (91, true, 23), (92, true, 23), (93, true, 4), (94, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (101, true, 4), (103, true, 4), (105, true, 46), (106, true, 4), (107, true, 4), (108, true, 4), (109, true, 4), (110, true, 50), (111, true, 50), (112, true, 50), (113, true, 23), (114, true, 23), (115, true, 23), (116, true, 4), (117, true, 4), (119, true, 4), (120, true, 4), (121, true, 4), (122, true, 4), (124, true, 4), (126, true, 4), (128, true, 46), (129, true, 4), (130, true, 2), (131, true, 2), (132, true, 4), (133, true, 4), (134, true, 46), (135, true, 23), (137, true, 23), (138, true, 23), (139, true, 23), (140, true, 23), (141, true, 46), (142, true, 4), (144, true, 4), (146, true, 46), (147, true, 4), (148, true, 4), (149, true, 4), (150, true, 4), (154, true, 46), (155, true, 4), (157, true, 46), (158, true, 4), (159, true, 46), (160, true, 4), (162, true, 23), (163, true, 46), (164, true, 50), (165, true, 514), (166, true, 46), (167, true, 46), (168, true, 46), (169, true, 4), (170, false, 464), (172, false, 4), (176, true, 560), (178, true, 50), (179, true, 150), (180, true, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse117_subset r hr


end ProofLab.Erdos1011N41
