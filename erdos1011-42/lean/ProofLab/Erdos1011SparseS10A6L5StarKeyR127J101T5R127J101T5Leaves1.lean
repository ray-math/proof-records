import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse1)
    (cert := [(0, true, 26), (1, true, 26), (2, true, 26), (4, true, 26), (10, true, 26), (11, true, 26), (12, true, 26), (13, true, 26), (17, true, 26), (18, true, 26), (19, true, 26), (20, true, 8), (22, true, 2), (23, true, 6), (24, true, 13), (27, true, 13), (29, true, 13), (31, true, 8), (35, true, 8), (37, true, 8), (38, true, 8), (40, true, 4), (43, true, 10), (44, true, 20), (45, true, 328), (46, true, 26), (49, true, 354), (52, true, 26), (53, true, 26), (55, true, 8), (56, true, 13), (58, true, 13), (59, true, 13), (67, true, 8), (68, true, 8), (71, true, 8), (73, true, 8), (76, true, 34), (80, true, 13), (81, true, 13), (85, true, 13), (93, true, 8), (94, true, 8), (97, true, 8), (99, true, 8), (101, true, 34), (103, true, 26), (106, true, 13), (108, true, 8), (110, true, 13), (112, true, 26), (115, true, 26), (118, true, 13), (119, true, 8), (121, true, 8), (125, true, 34), (126, true, 2), (127, true, 6), (128, true, 8), (131, true, 16), (132, true, 18), (136, true, 8), (140, true, 34), (144, true, 34), (145, true, 4), (147, true, 9), (148, true, 26), (150, true, 354), (151, true, 26), (152, true, 26), (154, false, 328), (159, true, 26), (163, true, 52), (164, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], some (1 : Int), none⟩, ⟨[(886, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse1)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (11, true, 6), (12, true, 6), (13, true, 6), (15, true, 6), (16, true, 3), (24, true, 3), (26, true, 3), (30, true, 3), (42, true, 6), (46, true, 6), (47, true, 6), (56, true, 3), (58, true, 3), (59, true, 3), (61, true, 2), (74, true, 3), (77, true, 3), (79, true, 3), (82, true, 3), (85, true, 3), (86, true, 8), (87, true, 6), (88, true, 5), (89, true, 6), (90, true, 8), (91, true, 3), (100, true, 6), (102, true, 2), (105, true, 3), (106, true, 4), (111, true, 6), (112, true, 3), (114, true, 5), (118, true, 4), (122, true, 3), (125, true, 3), (130, true, 3), (131, true, 3), (139, true, 3), (140, true, 3), (141, true, 6), (147, true, 3), (150, true, 6), (151, true, 6), (152, true, 6), (153, true, 6), (159, true, 12), (161, false, 2), (162, true, 36)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(758, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse1)
    (cert := [(0, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (15, true, 2), (17, true, 1), (25, true, 1), (26, true, 1), (29, true, 1), (42, true, 2), (46, true, 2), (47, true, 2), (57, true, 1), (58, true, 1), (59, true, 1), (62, true, 2), (63, true, 2), (64, true, 2), (65, true, 2), (74, true, 1), (75, true, 1), (78, true, 1), (82, true, 1), (84, true, 1), (100, true, 1), (101, true, 1), (104, true, 1), (107, true, 2), (111, true, 2), (112, true, 1), (115, true, 1), (117, true, 2), (123, true, 2), (131, true, 1), (134, true, 1), (137, true, 1), (138, true, 1), (143, true, 2), (147, true, 1), (149, true, 2), (150, true, 2), (152, true, 2), (159, true, 4), (161, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse1)
    (cert := [(0, true, 117), (3, true, 117), (5, true, 117), (6, true, 117), (8, true, 117), (9, true, 117), (11, true, 117), (12, true, 117), (14, true, 13), (15, true, 117), (16, true, 25), (17, true, 92), (21, true, 25), (22, true, 8), (23, true, 17), (24, true, 13), (25, true, 52), (28, true, 65), (29, true, 65), (32, true, 25), (33, true, 4), (34, true, 21), (36, true, 25), (39, true, 25), (41, true, 46), (42, true, 109), (46, true, 117), (47, true, 1142), (48, true, 1025), (50, true, 117), (51, true, 117), (54, true, 25), (56, true, 65), (58, true, 65), (59, true, 52), (60, true, 13), (66, true, 25), (69, true, 25), (70, true, 25), (72, true, 25), (75, true, 155), (78, true, 65), (83, true, 65), (84, true, 65), (92, true, 25), (95, true, 25), (96, true, 25), (98, true, 25), (100, true, 155), (102, true, 39), (106, true, 104), (107, true, 52), (109, true, 25), (110, true, 52), (111, true, 117), (113, true, 26), (115, true, 52), (116, true, 117), (117, true, 26), (119, true, 25), (120, true, 25), (124, true, 155), (127, true, 25), (129, true, 25), (133, true, 155), (135, true, 25), (137, true, 67), (138, true, 88), (142, true, 155), (146, true, 25), (147, true, 40), (149, true, 117), (150, true, 117), (151, true, 1142), (152, true, 117), (159, true, 1259), (160, true, 234), (161, false, 1025)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

