import ProofLab.Erdos1011SparseS10A7L5EdgeB1R127J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 8), (2, true, 8), (4, true, 8), (5, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (11, true, 12), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 16), (16, true, 8), (17, true, 8), (18, true, 140), (21, true, 8), (23, true, 3), (25, true, 3), (28, true, 3), (29, true, 8), (30, true, 8), (31, true, 4), (33, true, 8), (34, true, 132), (43, true, 3), (44, true, 3), (47, true, 3), (48, true, 20), (52, true, 3), (54, true, 3), (55, true, 3), (58, true, 20), (61, true, 8), (62, true, 5), (63, true, 5), (64, true, 5), (66, true, 2), (67, true, 8), (68, true, 5), (69, true, 3), (70, true, 5), (73, true, 8), (74, true, 2), (75, true, 13), (78, true, 20), (83, true, 20), (87, true, 20), (88, true, 4), (89, true, 8), (90, true, 8), (93, true, 40), (98, true, 3), (101, true, 7), (102, true, 8), (103, true, 132), (104, true, 8), (105, true, 8), (108, false, 8), (110, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(2, true, 2), (3, true, 2), (5, true, 2), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (15, true, 4), (16, true, 2), (17, true, 2), (18, true, 28), (20, true, 2), (22, true, 1), (25, true, 1), (27, true, 1), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 2), (36, true, 26), (42, true, 1), (44, true, 1), (47, true, 1), (50, true, 4), (52, true, 1), (53, true, 1), (56, true, 1), (59, true, 4), (61, true, 1), (62, true, 2), (65, true, 2), (67, true, 1), (68, true, 2), (69, true, 2), (73, true, 1), (74, true, 2), (75, true, 2), (81, true, 4), (84, true, 4), (85, true, 2), (86, true, 2), (90, true, 4), (95, true, 8), (98, true, 1), (101, true, 1), (102, true, 2), (104, true, 2), (105, true, 28), (106, true, 2), (108, false, 2), (110, true, 2), (111, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 20), (1, true, 20), (4, true, 20), (6, true, 20), (8, true, 20), (9, true, 20), (10, true, 180), (11, true, 20), (12, true, 20), (13, true, 20), (14, true, 20), (15, true, 20), (16, true, 20), (17, true, 20), (18, true, 340), (23, true, 32), (24, true, 8), (25, true, 20), (26, true, 20), (27, true, 20), (28, true, 20), (31, true, 5), (35, true, 20), (37, true, 20), (38, true, 160), (39, true, 160), (41, true, 4), (43, true, 36), (45, true, 40), (47, true, 40), (49, true, 5), (51, true, 4), (52, true, 36), (54, true, 40), (56, true, 40), (57, true, 5), (60, true, 16), (61, true, 32), (64, true, 28), (65, true, 36), (68, true, 80), (71, true, 20), (72, true, 20), (75, true, 80), (76, true, 20), (77, true, 20), (79, true, 5), (82, true, 5), (86, true, 5), (88, true, 5), (91, true, 20), (92, true, 5), (94, true, 20), (96, true, 5), (97, true, 15), (103, true, 20), (104, true, 20), (110, true, 20), (111, true, 20), (112, false, 160), (113, false, 160)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 3 ++ [⟨[(653, (1 : Int))], some (1 : Int), none⟩, ⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩, ⟨[(680, (1 : Int))], none, some (0 : Int)⟩, ⟨[(684, (1 : Int))], some (1 : Int), none⟩, ⟨[(692, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t3_sparse0)
    (cert := [(0, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 8), (12, true, 8), (13, true, 8), (14, true, 8), (15, true, 16), (16, true, 8), (17, true, 8), (18, true, 8), (19, true, 8), (20, true, 8), (21, true, 8), (23, true, 4), (26, true, 4), (28, true, 4), (31, true, 3), (33, true, 8), (35, true, 8), (37, true, 8), (40, true, 8), (41, true, 4), (45, true, 4), (46, true, 4), (49, true, 3), (52, true, 4), (53, true, 4), (55, true, 4), (57, true, 3), (61, true, 4), (62, true, 4), (63, true, 4), (66, true, 8), (68, true, 4), (73, true, 4), (75, true, 8), (80, true, 3), (82, true, 3), (85, true, 1), (86, true, 2), (88, true, 2), (89, true, 1), (91, true, 7), (94, true, 4), (99, true, 3), (100, true, 1), (102, true, 8), (103, true, 8), (104, true, 8), (108, false, 8), (110, true, 8), (111, true, 8), (113, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

