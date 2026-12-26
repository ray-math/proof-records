import ProofLab.Erdos1011SparseS10A6L5StarKeyR127J101T5R127J101T5Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse3)
    (cert := [(45, true, 1), (50, true, 1), (51, true, 1), (138, true, 1), (141, false, 1), (142, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse3)
    (cert := [(0, true, 1259), (1, true, 117), (2, true, 117), (4, true, 117), (6, true, 117), (7, true, 117), (8, true, 117), (11, true, 117), (12, true, 117), (13, true, 117), (14, true, 13), (15, true, 92), (16, true, 25), (17, true, 117), (20, true, 25), (22, true, 25), (25, true, 65), (26, true, 52), (27, true, 13), (28, true, 13), (29, true, 52), (30, true, 25), (33, true, 25), (35, true, 25), (38, true, 25), (39, true, 42), (40, true, 92), (41, true, 21), (46, true, 1259), (47, true, 1259), (48, true, 1142), (54, true, 25), (57, true, 65), (58, true, 65), (60, true, 65), (63, true, 25), (65, true, 25), (67, true, 25), (69, true, 25), (71, true, 155), (74, true, 65), (77, true, 65), (79, true, 65), (81, true, 25), (83, true, 25), (85, true, 25), (87, true, 25), (89, true, 155), (91, true, 117), (92, true, 52), (93, true, 26), (96, true, 25), (97, true, 52), (100, true, 26), (101, true, 117), (103, true, 39), (105, true, 117), (106, true, 13), (107, true, 26), (111, true, 25), (112, true, 25), (114, true, 155), (117, true, 25), (119, true, 25), (122, true, 155), (125, true, 25), (126, true, 155), (129, true, 21), (130, true, 92), (132, true, 42), (134, true, 25), (135, true, 40), (136, true, 1142), (137, true, 117), (138, true, 1259), (140, true, 117), (141, true, 2518), (143, false, 1142)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse3)
    (cert := [(0, true, 117), (2, true, 117), (5, true, 117), (9, true, 117), (10, true, 117), (11, true, 117), (12, true, 117), (13, true, 117), (14, true, 13), (16, true, 117), (18, true, 117), (19, true, 117), (21, true, 34), (23, true, 34), (24, true, 65), (26, true, 65), (29, true, 65), (31, true, 15), (32, true, 19), (34, true, 34), (36, true, 34), (37, true, 34), (41, true, 36), (42, true, 30), (43, true, 15), (44, true, 83), (49, true, 117), (50, true, 117), (51, true, 117), (52, true, 1511), (55, true, 34), (57, true, 65), (58, true, 13), (59, true, 52), (61, true, 52), (62, true, 13), (64, true, 34), (66, true, 34), (68, true, 34), (70, true, 34), (73, true, 164), (76, true, 65), (78, true, 65), (80, true, 65), (82, true, 34), (84, true, 34), (86, true, 34), (87, true, 34), (90, true, 164), (91, true, 52), (92, true, 117), (94, true, 26), (95, true, 34), (97, true, 104), (98, true, 52), (101, true, 39), (103, true, 117), (104, true, 52), (107, true, 13), (108, true, 13), (110, true, 34), (112, true, 34), (113, true, 117), (115, true, 47), (118, true, 34), (120, true, 34), (124, true, 164), (125, true, 34), (128, true, 164), (132, true, 164), (134, true, 34), (135, true, 31), (137, true, 117), (138, true, 117), (139, true, 117), (140, true, 117), (143, true, 351), (144, false, 1511)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R127J101t5_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 127 101 5 ++ [⟨[(648, (1 : Int))], none, some (0 : Int)⟩, ⟨[(652, (1 : Int))], some (1 : Int), none⟩, ⟨[(649, (1 : Int))], none, some (0 : Int)⟩, ⟨[(676, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R127J101t5_sparse3)
    (cert := [(0, true, 14), (2, true, 14), (3, true, 14), (5, true, 14), (7, true, 6), (9, true, 8), (11, true, 14), (12, true, 14), (13, true, 14), (15, true, 7), (24, true, 10), (26, true, 10), (29, true, 10), (42, true, 14), (49, true, 14), (50, true, 14), (51, true, 14), (53, true, 14), (56, true, 2), (57, true, 8), (58, true, 6), (59, true, 4), (61, true, 4), (62, true, 6), (72, true, 14), (75, true, 6), (76, true, 4), (78, true, 10), (80, true, 10), (88, true, 14), (91, true, 4), (92, true, 14), (93, true, 6), (97, true, 8), (98, true, 4), (99, true, 8), (101, true, 4), (102, true, 6), (103, true, 14), (104, true, 4), (108, true, 6), (109, true, 6), (113, true, 7), (116, true, 7), (121, true, 7), (123, true, 7), (127, true, 14), (131, true, 14), (133, true, 3), (135, true, 4), (138, true, 14), (139, true, 14), (140, true, 14), (143, true, 42), (144, true, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R127J101t5_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

