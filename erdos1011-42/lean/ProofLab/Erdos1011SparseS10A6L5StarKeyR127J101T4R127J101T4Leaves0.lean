import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T4R127J101T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 98), (2, true, 98), (3, true, 98), (4, true, 50), (7, true, 48), (9, true, 98), (10, true, 98), (11, true, 98), (12, true, 98), (15, true, 350), (17, true, 98), (18, true, 98), (19, true, 98), (20, true, 98), (23, true, 42), (25, true, 42), (28, true, 74), (30, true, 74), (32, true, 74), (36, true, 42), (38, true, 42), (41, true, 42), (44, true, 42), (46, true, 14), (47, true, 14), (48, true, 98), (49, true, 14), (53, true, 1526), (59, true, 42), (62, true, 74), (63, true, 50), (64, true, 24), (66, true, 24), (67, true, 50), (69, true, 252), (74, true, 42), (76, true, 42), (79, true, 42), (81, true, 42), (83, true, 140), (84, true, 24), (86, true, 50), (88, true, 74), (90, true, 74), (94, true, 42), (97, true, 42), (100, true, 42), (102, true, 42), (104, true, 140), (105, true, 98), (108, true, 28), (109, true, 46), (110, true, 42), (112, true, 24), (113, true, 148), (115, true, 48), (116, true, 2), (118, true, 24), (119, true, 48), (120, true, 100), (122, true, 50), (126, true, 42), (127, true, 42), (128, true, 98), (129, true, 14), (130, true, 28), (133, true, 42), (135, true, 42), (137, true, 140), (140, true, 42), (142, true, 140), (144, true, 25), (146, true, 17), (147, true, 7), (148, true, 98), (149, true, 98), (150, true, 98), (151, true, 98), (154, false, 140), (158, false, 1526), (159, false, 252)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩, ⟨[(772, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (7, true, 14), (9, true, 14), (10, true, 14), (11, true, 14), (12, true, 14), (17, true, 14), (20, true, 14), (23, true, 4), (24, true, 6), (25, true, 4), (27, true, 6), (28, true, 7), (30, true, 7), (32, true, 7), (36, true, 10), (38, true, 10), (41, true, 10), (44, true, 4), (45, true, 6), (48, true, 8), (50, true, 14), (51, true, 2), (52, true, 46), (53, true, 224), (59, true, 10), (60, true, 7), (64, true, 7), (66, true, 7), (70, true, 14), (71, true, 60), (72, true, 14), (73, true, 10), (76, true, 10), (79, true, 10), (81, true, 10), (83, true, 24), (84, true, 7), (88, true, 7), (90, true, 7), (93, true, 10), (97, true, 10), (100, true, 10), (102, true, 10), (104, true, 24), (105, true, 7), (109, true, 14), (110, true, 10), (111, true, 14), (112, true, 7), (118, true, 7), (119, true, 14), (125, true, 10), (127, true, 10), (128, true, 4), (129, true, 20), (133, true, 10), (135, true, 10), (137, true, 24), (140, true, 10), (142, true, 24), (145, true, 3), (146, true, 4), (148, true, 14), (149, true, 60), (150, true, 14), (151, true, 14), (154, false, 24), (155, false, 46), (158, false, 224), (159, true, 88)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 18), (1, true, 18), (2, true, 18), (8, true, 18), (10, true, 18), (11, true, 18), (12, true, 18), (13, true, 6), (14, true, 11), (16, true, 7), (18, true, 11), (19, true, 7), (22, true, 18), (23, true, 7), (26, true, 7), (29, true, 12), (30, true, 12), (32, true, 12), (35, true, 3), (37, true, 4), (39, true, 7), (42, true, 7), (44, true, 7), (46, true, 1), (47, true, 15), (48, true, 11), (49, true, 4), (54, true, 243), (55, true, 207), (56, true, 18), (58, true, 7), (60, true, 6), (61, true, 6), (64, true, 12), (67, true, 12), (73, true, 7), (75, true, 7), (77, true, 3), (78, true, 4), (80, true, 7), (82, true, 31), (85, true, 12), (87, true, 6), (88, true, 6), (91, true, 12), (93, true, 7), (96, true, 7), (98, true, 7), (101, true, 7), (103, true, 31), (105, true, 12), (106, true, 18), (107, true, 6), (110, true, 7), (113, true, 18), (114, true, 18), (117, true, 6), (118, true, 18), (119, true, 12), (123, true, 7), (127, true, 7), (129, true, 31), (131, true, 7), (134, true, 7), (136, true, 31), (138, true, 7), (141, true, 31), (146, true, 7), (147, true, 5), (148, true, 18), (149, true, 18), (150, true, 225), (151, true, 18), (152, true, 18), (153, true, 18), (154, false, 31), (157, false, 207), (158, true, 243), (159, false, 18), (160, false, 18)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t4_sparse0_subset r hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 4 ++ [⟨[(1093, (1 : Int))], some (1 : Int), none⟩, ⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(662, (1 : Int))], some (1 : Int), none⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1262, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(932, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t4_sparse0)
    (cert := [(0, true, 52), (2, true, 52), (3, true, 52), (4, true, 52), (5, true, 52), (6, true, 4), (10, true, 52), (11, true, 52), (12, true, 52), (13, true, 32), (14, true, 52), (16, true, 52), (19, true, 52), (21, true, 52), (22, true, 52), (23, true, 13), (24, true, 52), (27, true, 65), (28, true, 52), (29, true, 16), (30, true, 48), (31, true, 20), (33, true, 52), (34, true, 16), (35, true, 13), (36, true, 52), (40, true, 65), (43, true, 65), (45, true, 65), (51, true, 149), (54, true, 2055), (55, true, 1347), (57, true, 52), (58, true, 65), (61, true, 48), (62, true, 20), (64, true, 52), (65, true, 16), (66, true, 52), (68, true, 16), (73, true, 65), (75, true, 65), (77, true, 13), (78, true, 52), (80, true, 65), (82, true, 149), (86, true, 68), (89, true, 68), (92, true, 68), (93, true, 65), (95, true, 656), (96, true, 65), (99, true, 65), (101, true, 65), (103, true, 149), (109, true, 152), (110, true, 65), (112, true, 4), (114, true, 148), (116, true, 52), (121, true, 152), (122, true, 52), (123, true, 26), (124, true, 39), (127, true, 65), (129, true, 149), (132, true, 65), (134, true, 65), (136, true, 149), (139, true, 65), (141, true, 149), (143, true, 23), (144, true, 3), (146, true, 16), (148, true, 52), (149, true, 52), (150, true, 1347), (151, true, 52), (153, true, 104), (154, false, 149), (157, false, 1347), (158, true, 2055), (159, false, 104), (160, true, 52), (161, false, 656)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  exact erdos1011LP_s10a6l5star_R127J101t4_sparse0_subset r hr

