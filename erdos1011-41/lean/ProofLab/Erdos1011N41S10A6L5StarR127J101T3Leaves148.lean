import ProofLab.Erdos1011N41S10A6L5StarR127J101T3Sparse148

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf296 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse148)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 10), (6, true, 10), (8, true, 10), (9, true, 10), (10, true, 10), (11, true, 7), (12, true, 10), (14, true, 3), (15, true, 3), (17, true, 3), (19, true, 3), (22, true, 3), (23, true, 13), (27, true, 3), (29, true, 2), (30, true, 1), (32, true, 3), (33, true, 3), (34, true, 10), (35, true, 3), (36, true, 5), (38, true, 3), (41, true, 5), (42, true, 5), (43, true, 3), (45, true, 3), (46, true, 13), (48, true, 3), (50, true, 2), (51, true, 1), (53, true, 13), (55, true, 3), (57, true, 13), (59, true, 10), (61, true, 3), (63, true, 23), (65, true, 21), (66, true, 10), (67, true, 10), (68, true, 31), (69, true, 171), (70, true, 3), (71, true, 3), (72, true, 3), (73, true, 13), (74, true, 5), (75, true, 3), (78, true, 5), (79, true, 5), (81, true, 3), (83, true, 3), (84, true, 13), (87, true, 3), (89, true, 3), (90, true, 13), (92, true, 3), (93, true, 13), (95, true, 13), (96, true, 23), (98, true, 5), (101, true, 3), (102, true, 5), (103, true, 5), (105, true, 3), (106, true, 3), (108, true, 4), (109, true, 9), (111, true, 3), (112, true, 3), (114, true, 13), (115, true, 3), (117, true, 13), (118, true, 13), (120, true, 23), (121, true, 3), (124, true, 5), (125, true, 10), (126, true, 3), (127, true, 13), (129, true, 5), (130, true, 5), (131, true, 5), (133, true, 5), (134, true, 10), (135, true, 3), (137, true, 13), (140, true, 13), (141, true, 23), (143, true, 3), (144, true, 13), (146, true, 13), (147, true, 23), (149, true, 13), (150, true, 23), (152, true, 23), (153, true, 3), (154, true, 2), (155, true, 10), (156, true, 31), (157, true, 10), (158, true, 7), (159, true, 10), (160, false, 21), (161, false, 3), (162, true, 51), (164, false, 171), (165, false, 285)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse148_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t3_leaf297 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(7, (1 : Int))], none, some (0 : Int)⟩, ⟨[(8, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t3_sparse148)
    (cert := [(0, true, 34), (1, true, 30), (3, true, 34), (5, true, 34), (6, true, 34), (7, true, 4), (8, true, 34), (9, true, 34), (10, true, 34), (11, true, 34), (12, true, 30), (13, true, 4), (16, true, 4), (18, true, 4), (20, true, 4), (21, true, 4), (24, true, 8), (25, true, 30), (26, true, 4), (28, true, 4), (31, true, 4), (33, true, 4), (34, true, 38), (37, true, 17), (39, true, 4), (40, true, 17), (42, true, 17), (44, true, 4), (45, true, 4), (47, true, 38), (49, true, 4), (52, true, 4), (54, true, 38), (56, true, 4), (58, true, 38), (59, true, 10), (60, true, 6), (62, true, 22), (64, true, 72), (66, true, 34), (67, true, 34), (68, true, 34), (69, true, 476), (70, true, 4), (71, true, 4), (72, true, 4), (73, true, 38), (74, true, 17), (76, true, 4), (77, true, 17), (80, true, 17), (82, true, 4), (83, true, 4), (85, true, 30), (86, true, 8), (88, true, 4), (89, true, 4), (91, true, 38), (92, true, 4), (94, true, 38), (95, true, 38), (97, true, 72), (99, true, 17), (100, true, 4), (102, true, 17), (103, true, 17), (104, true, 4), (106, true, 4), (107, true, 38), (110, true, 4), (112, true, 4), (113, true, 38), (115, true, 4), (116, true, 38), (118, true, 38), (119, true, 72), (122, true, 4), (123, true, 34), (125, true, 17), (126, true, 4), (128, true, 38), (130, true, 34), (131, true, 17), (132, true, 17), (133, true, 17), (134, true, 17), (136, true, 4), (138, true, 38), (139, true, 24), (140, true, 14), (142, true, 72), (143, true, 4), (145, true, 38), (146, true, 38), (148, true, 72), (149, true, 38), (151, true, 72), (152, true, 72), (153, true, 4), (154, true, 13), (155, true, 34), (156, true, 34), (157, true, 30), (158, true, 34), (159, true, 34), (161, false, 4), (162, true, 102), (164, false, 476), (165, true, 34), (166, false, 814)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t3_sparse148_subset r hr


end ProofLab.Erdos1011N41
