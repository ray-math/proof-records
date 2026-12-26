import ProofLab.Erdos1011SparseS10A7L5EdgeB1R127J101T3Sparse2

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse2)
    (cert := [(1, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 2), (20, true, 42), (45, true, 2), (47, true, 2), (49, true, 2), (55, true, 6), (67, true, 4), (70, true, 42), (76, true, 38), (79, true, 2), (80, true, 2), (83, true, 2), (89, true, 6), (93, true, 2), (94, true, 2), (97, true, 2), (103, true, 4), (104, true, 2), (107, true, 2), (108, true, 4), (109, true, 2), (110, true, 2), (111, true, 4), (112, true, 2), (114, true, 2), (115, true, 4), (116, true, 2), (118, true, 6), (122, true, 6), (127, true, 6), (129, true, 4), (130, true, 2), (131, true, 12), (138, true, 2), (141, true, 1), (142, true, 4), (145, true, 4), (146, true, 4), (151, true, 4), (152, true, 42), (153, false, 38)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 4292), (3, true, 4540), (7, true, 2108), (8, true, 4216), (10, true, 2184), (12, true, 4540), (13, true, 4540), (14, true, 4540), (15, true, 4540), (16, true, 4540), (17, true, 4540), (18, true, 4540), (19, true, 4540), (20, true, 4540), (21, true, 4540), (22, true, 324), (23, true, 248), (24, true, 324), (25, true, 248), (26, true, 324), (27, true, 248), (28, true, 324), (29, true, 248), (30, true, 324), (31, true, 248), (32, true, 324), (33, true, 248), (34, true, 324), (35, true, 248), (36, true, 324), (37, true, 248), (38, true, 324), (39, true, 248), (40, true, 324), (41, true, 124), (42, true, 124), (43, true, 324), (44, true, 248), (45, true, 1984), (47, true, 1984), (48, true, 324), (49, true, 1984), (50, true, 248), (51, true, 324), (52, true, 248), (53, true, 324), (54, true, 248), (56, true, 1023), (58, true, 244), (59, true, 80), (60, true, 248), (61, true, 324), (62, true, 248), (66, true, 248), (67, true, 3968), (68, true, 4292), (69, true, 972), (71, true, 160), (72, true, 164), (73, true, 248), (74, true, 324), (75, true, 248), (77, true, 4216), (78, true, 4216), (79, true, 1984), (80, true, 1984), (81, true, 324), (82, true, 648), (83, true, 1336), (84, true, 248), (85, true, 324), (86, true, 248), (87, true, 324), (88, true, 248), (90, true, 1023), (91, true, 324), (92, true, 248), (93, true, 1984), (94, true, 1984), (96, true, 324), (97, true, 1984), (98, true, 248), (99, true, 324), (100, true, 248), (101, true, 324), (102, true, 248), (103, true, 1023), (105, true, 324), (106, true, 248), (107, true, 1984), (108, true, 3968), (110, true, 1984), (111, true, 3968), (113, true, 324), (114, true, 1660), (115, true, 4292), (117, true, 248), (119, true, 1023), (120, true, 324), (121, true, 248), (123, true, 1023), (125, true, 324), (126, true, 248), (128, true, 1023), (129, true, 1023), (132, true, 124), (133, true, 899), (134, true, 3968), (136, true, 324), (137, true, 248), (139, true, 1023), (140, true, 961), (142, true, 4216), (143, true, 4216), (144, true, 3968), (145, true, 3968), (146, true, 3968), (147, true, 324), (148, true, 248), (149, false, 324), (151, true, 9232), (153, true, 8432)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (6, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (46, true, 1), (47, true, 1), (49, true, 1), (57, true, 1), (63, true, 2), (64, true, 2), (65, true, 2), (79, true, 1), (80, true, 1), (83, true, 1), (89, true, 1), (93, true, 1), (95, true, 1), (97, true, 1), (103, true, 1), (107, true, 2), (108, true, 1), (110, true, 2), (111, true, 1), (114, true, 1), (115, true, 2), (119, true, 1), (124, true, 1), (128, true, 1), (130, true, 1), (131, true, 1), (135, true, 2), (139, true, 1), (142, true, 2), (144, true, 2), (145, true, 2), (146, true, 2), (149, true, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

