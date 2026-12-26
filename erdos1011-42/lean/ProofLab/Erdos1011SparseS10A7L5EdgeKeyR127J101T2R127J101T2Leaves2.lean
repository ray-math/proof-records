import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(0, true, 272), (6, true, 272), (8, true, 248), (10, true, 248), (11, true, 4340), (13, true, 24), (14, true, 372), (15, true, 272), (16, true, 272), (17, true, 272), (18, true, 4364), (19, true, 272), (20, true, 272), (21, true, 272), (25, true, 24), (27, true, 24), (28, true, 24), (30, true, 24), (31, true, 24), (33, true, 24), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 24), (39, true, 24), (41, true, 133), (42, true, 115), (43, true, 18), (44, true, 24), (45, true, 133), (46, true, 16), (47, true, 8), (48, true, 24), (49, true, 124), (51, true, 248), (52, true, 248), (53, true, 24), (54, true, 24), (55, true, 4364), (56, true, 3756), (57, true, 4092), (62, true, 24), (63, true, 24), (67, true, 133), (71, true, 133), (73, true, 24), (74, true, 133), (76, true, 24), (77, true, 24), (81, true, 620), (83, true, 24), (85, true, 133), (87, true, 133), (88, true, 24), (89, true, 133), (90, true, 24), (91, true, 24), (95, true, 620), (97, true, 24), (98, true, 248), (99, true, 115), (100, true, 115), (101, true, 272), (102, true, 3), (104, true, 230), (105, true, 115), (106, true, 139), (107, true, 269), (108, true, 24), (109, true, 272), (110, true, 6), (111, true, 475), (115, true, 620), (117, true, 24), (121, true, 620), (122, true, 16), (123, true, 8), (124, true, 124), (125, true, 248), (126, true, 248), (129, true, 620), (133, true, 1240), (134, true, 24), (135, true, 133), (136, true, 177), (137, true, 248), (138, true, 248), (139, true, 4092), (140, true, 248), (141, true, 248), (142, true, 24), (143, false, 24), (145, false, 4092), (146, true, 8120)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(0, true, 34), (2, true, 31), (6, true, 34), (10, true, 31), (11, true, 31), (13, true, 3), (14, true, 31), (15, true, 34), (16, true, 34), (17, true, 34), (18, true, 34), (19, true, 34), (20, true, 34), (21, true, 34), (22, true, 34), (23, true, 428), (24, true, 25), (26, true, 3), (27, true, 3), (28, true, 1), (29, true, 2), (30, true, 3), (31, true, 3), (32, true, 1), (33, true, 2), (34, true, 3), (36, true, 3), (37, true, 3), (38, true, 3), (40, true, 3), (41, true, 10), (43, true, 10), (44, true, 3), (45, true, 10), (47, true, 3), (48, true, 3), (51, true, 62), (53, true, 3), (54, true, 3), (58, true, 434), (59, true, 34), (62, true, 3), (64, true, 3), (66, true, 10), (68, true, 403), (71, true, 1), (72, true, 9), (73, true, 3), (74, true, 10), (75, true, 3), (77, true, 3), (80, true, 62), (82, true, 3), (84, true, 10), (86, true, 10), (88, true, 3), (89, true, 10), (90, true, 3), (91, true, 3), (93, true, 31), (94, true, 31), (96, true, 3), (98, true, 21), (99, true, 11), (100, true, 31), (102, true, 9), (103, true, 30), (104, true, 11), (105, true, 31), (108, true, 3), (109, true, 34), (110, true, 14), (111, true, 24), (114, true, 62), (116, true, 3), (120, true, 62), (123, true, 3), (124, true, 31), (125, true, 31), (127, true, 62), (132, true, 124), (134, true, 3), (135, true, 10), (136, true, 21), (138, true, 31), (139, true, 31), (140, true, 31), (141, true, 31), (142, true, 3), (143, false, 3), (144, false, 403), (145, true, 468)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (6, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 12), (22, true, 2), (23, true, 2), (24, true, 2), (41, true, 1), (43, true, 1), (45, true, 1), (50, true, 2), (60, true, 10), (66, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (74, true, 1), (79, true, 2), (84, true, 1), (86, true, 1), (89, true, 1), (93, true, 2), (98, true, 1), (100, true, 2), (103, true, 1), (105, true, 2), (109, true, 2), (111, true, 1), (113, true, 2), (119, true, 2), (126, true, 2), (128, true, 2), (130, true, 2), (131, true, 2), (135, true, 1), (138, true, 12), (139, true, 2), (144, true, 4), (145, false, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse2)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 2), (23, true, 14), (24, true, 2), (41, true, 1), (42, true, 1), (45, true, 1), (49, true, 2), (61, true, 14), (65, true, 12), (66, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (74, true, 1), (78, true, 2), (85, true, 1), (87, true, 1), (89, true, 1), (92, true, 2), (98, true, 1), (99, true, 1), (100, true, 1), (104, true, 2), (105, true, 1), (109, true, 2), (111, true, 1), (112, true, 2), (118, true, 2), (124, true, 2), (128, true, 2), (130, true, 4), (135, true, 1), (137, true, 2), (140, true, 2), (144, true, 4), (145, true, 14), (146, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

