import ProofLab.Erdos1011SparseS10A7L5EdgeB1R127J101T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(1, true, 8), (3, true, 8), (5, true, 8), (10, true, 8), (11, true, 8), (12, true, 8), (15, true, 8), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (22, true, 8), (23, true, 8), (24, true, 8), (36, true, 4), (39, true, 4), (42, true, 4), (46, true, 3), (59, true, 8), (60, true, 8), (61, true, 8), (64, true, 4), (65, true, 4), (68, true, 4), (72, true, 3), (76, true, 4), (79, true, 4), (82, true, 4), (86, true, 3), (90, true, 4), (91, true, 8), (94, true, 4), (96, true, 8), (100, true, 4), (102, true, 8), (103, true, 1), (105, true, 2), (108, true, 3), (112, true, 3), (116, true, 3), (118, true, 1), (119, true, 2), (121, true, 8), (125, true, 3), (126, true, 1), (129, true, 8), (130, true, 8), (131, true, 8), (132, true, 8), (137, true, 8), (138, true, 8), (139, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(18, true, 1), (51, true, 1), (56, true, 1), (57, true, 1), (135, false, 1), (136, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 248), (1, true, 8), (5, true, 248), (8, true, 232), (9, true, 232), (10, true, 8), (11, true, 4200), (12, true, 240), (13, true, 240), (14, true, 360), (15, true, 248), (16, true, 248), (17, true, 248), (18, true, 4208), (19, true, 248), (20, true, 248), (21, true, 248), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 8), (29, true, 8), (30, true, 8), (31, true, 8), (32, true, 8), (33, true, 8), (34, true, 8), (35, true, 8), (37, true, 123), (40, true, 123), (41, true, 8), (42, true, 123), (43, true, 8), (44, true, 8), (46, true, 120), (47, true, 240), (48, true, 240), (49, true, 8), (50, true, 8), (52, true, 3736), (53, true, 3612), (54, true, 3960), (62, true, 8), (63, true, 8), (64, true, 123), (66, true, 123), (67, true, 8), (69, true, 123), (70, true, 8), (71, true, 8), (74, true, 600), (75, true, 8), (76, true, 117), (78, true, 6), (79, true, 123), (81, true, 8), (82, true, 123), (83, true, 8), (84, true, 8), (87, true, 600), (88, true, 8), (89, true, 117), (91, true, 240), (92, true, 124), (93, true, 242), (94, true, 240), (95, true, 117), (96, true, 240), (97, true, 1), (98, true, 125), (99, true, 8), (100, true, 248), (101, true, 2), (102, true, 473), (106, true, 600), (107, true, 8), (110, true, 600), (111, true, 8), (112, true, 240), (113, true, 120), (114, true, 240), (117, true, 600), (122, true, 1200), (123, true, 8), (124, true, 123), (127, true, 177), (128, true, 232), (129, true, 240), (130, true, 4200), (131, true, 8), (132, true, 240), (133, true, 8), (134, false, 8), (135, true, 7348), (136, false, 3960)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse1)
    (cert := [(0, true, 4), (2, true, 4), (4, true, 4), (5, true, 4), (6, true, 4), (7, true, 4), (12, true, 4), (13, true, 4), (14, true, 4), (15, true, 4), (16, true, 4), (17, true, 4), (18, true, 4), (19, true, 4), (20, true, 4), (21, true, 56), (22, true, 4), (23, true, 4), (24, true, 4), (37, true, 1), (38, true, 1), (42, true, 1), (45, true, 4), (46, true, 4), (55, true, 4), (58, true, 52), (64, true, 1), (65, true, 1), (69, true, 1), (73, true, 8), (77, true, 1), (80, true, 1), (82, true, 1), (85, true, 8), (89, true, 3), (90, true, 3), (91, true, 3), (94, true, 2), (95, true, 4), (96, true, 3), (100, true, 4), (101, true, 2), (102, true, 3), (104, true, 8), (109, true, 8), (114, true, 8), (115, true, 4), (116, true, 4), (120, true, 16), (124, true, 1), (127, true, 3), (128, true, 4), (129, true, 52), (131, true, 4), (136, true, 4), (137, false, 52)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

