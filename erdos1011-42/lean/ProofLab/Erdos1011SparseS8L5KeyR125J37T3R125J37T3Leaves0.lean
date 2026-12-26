import ProofLab.Erdos1011SparseS8L5KeyR125J37T3R125J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 28), (4, true, 10), (8, true, 22), (9, true, 10), (10, true, 16), (12, true, 6), (13, true, 50), (14, true, 7), (15, true, 7), (18, true, 6), (20, true, 8), (21, true, 4), (22, true, 7), (23, true, 6), (24, true, 75), (26, true, 6), (29, true, 6), (31, true, 6), (33, true, 12), (34, true, 12), (35, true, 12), (42, true, 7), (44, true, 27), (45, true, 25), (46, true, 21), (47, true, 7), (57, true, 22), (58, true, 22), (59, true, 22), (63, true, 12), (64, true, 7), (66, true, 27), (67, true, 3), (68, true, 21), (73, true, 14), (74, true, 1), (75, true, 10), (76, true, 9), (77, true, 6), (85, true, 7), (89, true, 6), (90, true, 12), (91, true, 6), (92, true, 7), (94, true, 26), (95, true, 28), (96, true, 34), (97, true, 16), (100, true, 6), (101, true, 12), (102, true, 12), (103, true, 6), (104, true, 12), (105, true, 6), (106, true, 6), (107, true, 6), (108, true, 12), (109, true, 6), (110, true, 6), (111, true, 6), (112, true, 6), (113, true, 6), (114, false, 12), (115, false, 75), (116, false, 79)])
    (bcert := [(294, false, 22), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1268, false, 6), (1284, false, 6), (1288, false, 6), (1292, false, 6), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1348, false, 6), (1352, false, 6), (1356, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 20), (1, true, 16), (3, true, 16), (5, true, 21), (6, true, 5), (8, true, 21), (9, true, 2), (10, true, 20), (11, true, 19), (12, true, 1), (13, true, 10), (16, true, 9), (17, true, 21), (18, true, 1), (23, true, 1), (25, true, 1), (28, true, 1), (30, true, 1), (36, true, 103), (40, true, 31), (45, true, 9), (46, true, 21), (48, true, 20), (49, true, 3), (50, true, 20), (51, true, 31), (53, true, 20), (54, true, 10), (55, true, 20), (56, true, 10), (57, true, 61), (61, true, 1), (67, true, 9), (68, true, 21), (71, true, 1), (80, true, 1), (84, true, 12), (85, true, 19), (87, true, 1), (93, true, 15), (95, true, 11), (97, true, 4), (99, true, 1), (116, true, 13), (117, false, 103)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 1), (3, true, 2), (5, true, 2), (6, true, 1), (8, true, 2), (10, true, 2), (11, true, 2), (16, true, 2), (37, true, 2), (38, true, 6), (41, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (52, true, 2), (53, true, 2), (55, true, 2), (58, true, 4), (68, true, 2), (85, true, 2), (93, true, 1), (96, true, 2), (116, true, 4), (117, true, 2), (118, false, 6)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 37 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J37t3_sparse0)
    (cert := [(0, true, 5), (1, true, 2), (5, true, 4), (7, true, 2), (8, true, 4), (9, true, 3), (10, true, 3), (11, true, 2), (12, true, 1), (19, true, 1), (24, true, 14), (27, true, 1), (32, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (37, true, 4), (39, true, 4), (43, true, 1), (46, true, 4), (48, true, 5), (49, true, 5), (50, true, 5), (59, true, 4), (60, true, 1), (61, true, 1), (62, true, 1), (65, true, 1), (68, true, 4), (69, true, 1), (70, true, 1), (72, true, 1), (78, true, 1), (79, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (85, true, 1), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (91, true, 1), (94, true, 2), (95, true, 5), (96, true, 5), (97, true, 4), (98, true, 1), (114, false, 1), (115, false, 14), (116, true, 11), (117, true, 4), (118, true, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

