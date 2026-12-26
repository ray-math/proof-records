import ProofLab.Erdos1011SparseS10A5L7KeyR247J149T3R247J149T3Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse3)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (28, true, 1), (34, true, 1), (37, true, 1), (46, true, 2), (58, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (66, true, 4), (69, true, 2), (70, true, 1), (76, true, 2), (79, true, 1), (85, true, 1), (97, true, 2), (113, true, 1), (117, true, 2), (118, true, 1), (127, true, 2), (130, true, 1), (134, true, 1), (135, true, 2), (139, true, 1), (141, true, 2), (142, true, 1), (152, true, 2), (158, true, 2), (164, true, 2), (168, true, 2), (178, true, 1), (181, true, 2), (182, true, 2), (183, true, 2), (187, true, 2), (189, true, 2), (190, false, 2), (191, true, 10)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], some (1 : Int), none⟩, ⟨[(646, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse3)
    (cert := [(0, true, 433), (1, true, 158), (4, true, 408), (5, true, 67), (6, true, 267), (9, true, 208), (10, true, 75), (11, true, 433), (12, true, 141), (13, true, 408), (15, true, 408), (16, true, 333), (17, true, 25), (18, true, 25), (19, true, 25), (21, true, 25), (22, true, 25), (23, true, 25), (24, true, 25), (25, true, 25), (26, true, 25), (27, true, 204), (29, true, 25), (31, true, 25), (32, true, 25), (33, true, 25), (35, true, 204), (36, true, 25), (37, true, 204), (38, true, 25), (39, true, 25), (42, true, 25), (44, true, 25), (48, true, 340), (49, true, 25), (50, true, 25), (51, true, 25), (52, true, 25), (53, true, 25), (54, true, 25), (55, true, 25), (56, true, 25), (57, true, 25), (59, true, 408), (60, true, 229), (61, true, 408), (62, true, 25), (67, true, 25), (69, true, 408), (70, true, 204), (71, true, 25), (74, true, 25), (75, true, 125), (76, true, 204), (77, true, 25), (78, true, 25), (80, true, 204), (81, true, 25), (84, true, 204), (86, true, 25), (87, true, 25), (91, true, 25), (94, true, 25), (97, true, 136), (98, true, 68), (99, true, 136), (100, true, 25), (101, true, 25), (102, true, 25), (103, true, 25), (104, true, 25), (105, true, 25), (106, true, 25), (107, true, 25), (108, true, 25), (109, true, 24), (110, true, 1), (111, true, 25), (112, true, 204), (118, true, 79), (119, true, 433), (120, true, 100), (123, true, 25), (128, true, 340), (129, true, 204), (131, true, 25), (132, true, 25), (133, true, 25), (134, true, 433), (137, true, 179), (138, true, 25), (140, true, 204), (141, true, 229), (142, true, 229), (143, true, 154), (144, true, 25), (147, true, 25), (150, true, 68), (153, true, 272), (156, true, 283), (158, true, 57), (159, true, 25), (161, true, 340), (165, true, 25), (167, true, 68), (169, true, 272), (170, true, 25), (171, true, 25), (172, true, 25), (173, true, 25), (174, true, 25), (175, true, 17), (176, true, 8), (178, true, 170), (179, true, 34), (180, true, 433), (181, true, 433), (182, true, 433), (183, true, 433), (184, true, 408), (185, true, 25), (187, true, 329), (189, true, 408), (190, true, 1045)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (16, true, 2), (20, true, 1), (27, true, 1), (30, true, 1), (35, true, 1), (37, true, 1), (40, true, 1), (41, true, 1), (43, true, 1), (45, true, 1), (46, true, 1), (48, true, 2), (68, true, 19), (70, true, 1), (72, true, 1), (80, true, 1), (82, true, 2), (83, true, 2), (84, true, 1), (88, true, 1), (90, true, 1), (92, true, 1), (95, true, 1), (96, true, 3), (112, true, 1), (115, true, 1), (116, true, 1), (118, true, 1), (119, true, 2), (121, true, 1), (124, true, 1), (126, true, 3), (129, true, 1), (134, true, 2), (136, true, 1), (139, true, 1), (141, true, 1), (143, true, 2), (146, true, 1), (149, true, 1), (151, true, 3), (155, true, 1), (157, true, 3), (160, true, 1), (162, true, 3), (166, true, 1), (169, true, 2), (177, true, 1), (180, true, 2), (181, true, 2), (183, true, 1), (184, true, 2), (186, true, 4), (190, false, 19)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a5l7_R247J149t3_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 7 5 73 21 0 247 149 3 ++ [⟨[(678, (1 : Int))], none, some (0 : Int)⟩, ⟨[(552, (1 : Int))], some (1 : Int), none⟩, ⟨[(564, (1 : Int))], some (1 : Int), none⟩, ⟨[(568, (1 : Int))], some (1 : Int), none⟩, ⟨[(613, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a5l7_R247J149t3_sparse3)
    (cert := [(0, true, 20), (1, true, 20), (7, true, 20), (8, true, 20), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 15), (15, true, 20), (16, true, 20), (20, true, 1), (27, true, 10), (30, true, 1), (35, true, 10), (37, true, 10), (40, true, 1), (41, true, 1), (43, true, 1), (45, true, 1), (47, true, 1), (48, true, 20), (69, true, 20), (70, true, 10), (73, true, 1), (80, true, 10), (82, true, 20), (83, true, 20), (84, true, 10), (89, true, 1), (90, true, 1), (93, true, 1), (95, true, 1), (97, true, 18), (98, true, 3), (112, true, 10), (114, true, 1), (116, true, 1), (118, true, 10), (119, true, 20), (122, true, 1), (124, true, 1), (125, true, 9), (128, true, 12), (129, true, 10), (134, true, 20), (136, true, 10), (139, true, 10), (141, true, 10), (143, true, 20), (145, true, 1), (148, true, 1), (152, true, 16), (154, true, 5), (155, true, 1), (156, true, 18), (158, true, 3), (160, true, 1), (161, true, 8), (163, true, 13), (166, true, 1), (169, true, 20), (177, true, 1), (178, true, 9), (180, true, 20), (181, true, 20), (183, true, 4), (184, true, 20), (186, true, 40), (190, true, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a5l7_R247J149t3_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

