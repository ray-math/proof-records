import ProofLab.Erdos1011SparseS10A7L5EdgeKeyR127J101T2R127J101T2Sparse3

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse3)
    (cert := [(1, true, 2), (2, true, 2), (4, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 2), (17, true, 2), (18, true, 2), (19, true, 14), (31, true, 1), (33, true, 1), (34, true, 1), (40, true, 2), (47, true, 14), (53, true, 1), (54, true, 2), (55, true, 2), (56, true, 1), (58, true, 1), (62, true, 2), (65, true, 12), (67, true, 1), (68, true, 1), (71, true, 1), (75, true, 2), (78, true, 1), (79, true, 2), (81, true, 1), (82, true, 2), (83, true, 1), (84, true, 2), (87, true, 2), (91, true, 2), (95, true, 2), (96, true, 2), (99, true, 4), (105, true, 1), (108, true, 2), (111, true, 2), (112, true, 2), (115, true, 4), (116, true, 14), (118, false, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(744, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(741, (1 : Int))], none, some (0 : Int)⟩, ⟨[(869, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse3)
    (cert := [(2, true, 62), (3, true, 68), (7, true, 68), (8, true, 62), (9, true, 62), (10, true, 68), (11, true, 68), (12, true, 68), (13, true, 68), (14, true, 68), (15, true, 68), (16, true, 68), (17, true, 68), (18, true, 68), (19, true, 68), (20, true, 6), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 31), (33, true, 31), (34, true, 31), (36, true, 6), (37, true, 6), (38, true, 6), (41, true, 6), (42, true, 6), (46, true, 6), (47, true, 68), (50, true, 6), (51, true, 6), (52, true, 68), (53, true, 31), (54, true, 62), (55, true, 62), (56, true, 31), (58, true, 31), (59, true, 6), (60, true, 6), (61, true, 6), (64, true, 6), (66, true, 68), (67, true, 31), (68, true, 31), (71, true, 31), (72, true, 6), (73, true, 6), (74, true, 6), (77, true, 6), (78, true, 31), (79, true, 62), (81, true, 31), (82, true, 62), (83, true, 31), (84, true, 62), (86, true, 6), (89, true, 2), (90, true, 4), (93, true, 6), (101, true, 62), (103, true, 4), (104, true, 2), (107, true, 31), (108, true, 68), (109, true, 68), (110, true, 62), (111, true, 62), (112, true, 62), (113, true, 6), (115, true, 124), (116, true, 68), (117, true, 68), (118, true, 68)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse3)
    (cert := [(0, true, 2), (1, true, 2), (3, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 2), (16, true, 10), (17, true, 2), (18, true, 2), (19, true, 2), (32, true, 1), (33, true, 1), (35, true, 1), (40, true, 2), (43, true, 2), (44, true, 2), (45, true, 2), (48, true, 8), (53, true, 1), (57, true, 1), (58, true, 1), (63, true, 2), (67, true, 1), (69, true, 1), (70, true, 1), (76, true, 2), (78, true, 2), (79, true, 1), (80, true, 1), (81, true, 2), (83, true, 2), (85, true, 1), (88, true, 2), (92, true, 2), (94, true, 2), (97, true, 2), (100, true, 2), (102, true, 2), (105, true, 1), (108, true, 2), (110, true, 2), (111, true, 10), (112, true, 2), (114, true, 6), (115, false, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 2 ++ [⟨[(653, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t2_sparse3)
    (cert := [(0, true, 8), (1, true, 8), (3, true, 8), (6, true, 8), (7, true, 8), (9, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (32, true, 4), (33, true, 4), (35, true, 4), (39, true, 1), (40, true, 2), (43, true, 8), (44, true, 8), (45, true, 8), (49, true, 8), (53, true, 4), (57, true, 4), (58, true, 4), (62, true, 3), (67, true, 4), (69, true, 4), (70, true, 4), (75, true, 3), (78, true, 8), (79, true, 4), (80, true, 4), (81, true, 8), (83, true, 8), (85, true, 4), (87, true, 3), (92, true, 3), (94, true, 3), (96, true, 3), (98, true, 1), (100, true, 8), (101, true, 2), (106, true, 3), (107, true, 1), (108, true, 8), (110, true, 8), (111, true, 8), (112, true, 8), (114, true, 24), (115, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t2_sparse3_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

