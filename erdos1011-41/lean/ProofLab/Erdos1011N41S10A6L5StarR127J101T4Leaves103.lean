import ProofLab.Erdos1011N41S10A6L5StarR127J101T4Sparse103

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf206 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩, ⟨[(888, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩, ⟨[(888, (1 : Int))], none, some (0 : Int)⟩, ⟨[(996, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse103)
    (cert := [(0, true, 34), (3, true, 4), (5, true, 4), (6, true, 38), (7, true, 30), (9, true, 30), (10, true, 4), (11, true, 38), (12, true, 4), (13, true, 8), (14, true, 34), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 4), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 4), (29, true, 4), (30, true, 4), (31, true, 4), (32, true, 4), (33, true, 4), (35, true, 4), (36, true, 4), (37, true, 17), (39, true, 4), (40, true, 17), (42, true, 4), (43, true, 17), (44, true, 4), (45, true, 4), (47, true, 4), (48, true, 4), (49, true, 4), (50, true, 4), (51, true, 4), (54, true, 38), (56, true, 4), (57, true, 4), (58, true, 244), (61, true, 2), (62, true, 2), (64, true, 4), (66, true, 4), (67, true, 210), (70, true, 17), (73, true, 4), (74, true, 17), (76, true, 4), (77, true, 17), (79, true, 4), (80, true, 4), (81, true, 4), (82, true, 4), (83, true, 4), (85, true, 4), (86, true, 4), (89, true, 38), (91, true, 4), (92, true, 17), (95, true, 17), (96, true, 4), (97, true, 17), (98, true, 8), (100, true, 4), (102, true, 4), (105, true, 34), (106, true, 38), (107, true, 38), (108, true, 38), (109, true, 38), (110, true, 38), (111, true, 38), (112, true, 4), (113, true, 34), (114, true, 244), (115, true, 38), (116, true, 4), (117, true, 17), (119, true, 34), (121, true, 4), (123, true, 34), (124, true, 17), (126, true, 4), (128, true, 13), (129, true, 38), (130, true, 4), (133, true, 20), (134, true, 18), (135, true, 4), (137, true, 4), (139, true, 32), (141, true, 6), (142, true, 4), (145, true, 34), (147, true, 17), (148, true, 30), (149, true, 34), (150, true, 38), (151, true, 8), (152, true, 38), (153, true, 34), (154, true, 4), (155, false, 38), (157, true, 244), (159, false, 214), (160, true, 228), (161, true, 8), (162, true, 316)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse103_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s10a6l5star_R127J101t4_leaf207 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s10a6l5star_R127J101t4_sparse103)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (3, true, 18), (4, true, 18), (8, true, 18), (11, true, 18), (12, true, 18), (13, true, 18), (14, true, 18), (15, true, 16), (16, true, 18), (28, true, 2), (34, true, 2), (38, true, 9), (41, true, 9), (43, true, 9), (46, true, 2), (49, true, 2), (52, true, 2), (53, true, 2), (55, true, 20), (58, true, 18), (59, true, 156), (60, true, 18), (63, true, 16), (65, true, 2), (68, true, 18), (69, true, 156), (71, true, 9), (72, true, 138), (75, true, 9), (78, true, 9), (80, true, 2), (84, true, 2), (87, true, 2), (88, true, 2), (90, true, 20), (93, true, 9), (94, true, 9), (97, true, 9), (99, true, 2), (101, true, 2), (103, true, 2), (104, true, 2), (105, true, 10), (106, true, 10), (118, true, 18), (120, true, 9), (122, true, 2), (124, true, 9), (125, true, 18), (127, true, 9), (128, true, 9), (129, true, 9), (131, true, 2), (132, true, 2), (134, true, 20), (136, true, 2), (138, true, 2), (140, true, 20), (143, true, 2), (144, true, 20), (146, true, 2), (147, true, 7), (150, true, 18), (151, true, 18), (152, true, 18), (155, false, 20), (157, true, 192), (158, true, 16), (159, true, 174), (161, false, 138)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_n41_s10a6l5star_R127J101t4_sparse103_subset r hr


end ProofLab.Erdos1011N41
