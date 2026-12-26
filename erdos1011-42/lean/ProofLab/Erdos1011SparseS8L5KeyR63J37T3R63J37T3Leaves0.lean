import ProofLab.Erdos1011SparseS8L5KeyR63J37T3R63J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse0)
    (cert := [(0, true, 2), (2, true, 1), (5, true, 2), (7, true, 1), (8, true, 2), (9, true, 1), (10, true, 4), (16, true, 2), (19, true, 2), (21, true, 2), (26, true, 2), (27, true, 2), (28, true, 2), (36, true, 2), (41, true, 2), (43, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (59, true, 69), (63, true, 9), (67, true, 6), (70, true, 9), (72, true, 6), (75, true, 9), (76, true, 1), (77, true, 5), (82, true, 6), (88, true, 6), (92, true, 12), (94, true, 2), (96, true, 1), (101, true, 3), (102, true, 3), (105, true, 1), (106, true, 2), (107, true, 2), (110, false, 69)])
    (bcert := [(166, false, 1), (172, false, 1), (180, false, 1), (230, false, 1), (236, false, 1), (244, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse0)
    (cert := [(0, true, 10), (5, true, 10), (6, true, 2), (7, true, 3), (8, true, 7), (9, true, 6), (10, true, 11), (12, true, 18), (15, true, 1), (18, true, 18), (20, true, 1), (22, true, 9), (23, true, 9), (24, true, 1), (25, true, 9), (29, true, 1), (30, true, 1), (33, true, 1), (34, true, 1), (35, true, 138), (37, true, 159), (40, true, 18), (42, true, 1), (46, true, 18), (48, true, 1), (49, true, 18), (51, true, 38), (54, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (60, true, 6), (61, true, 9), (62, true, 9), (63, true, 2), (65, true, 18), (66, true, 38), (68, true, 9), (69, true, 9), (70, true, 2), (71, true, 1), (73, true, 10), (74, true, 10), (78, true, 9), (79, true, 9), (80, true, 38), (83, true, 1), (85, true, 38), (90, true, 58), (93, true, 1), (94, true, 5), (95, true, 14), (97, true, 1), (98, true, 1), (99, true, 18), (103, true, 9), (104, true, 1), (105, true, 10), (106, true, 1), (107, true, 9), (108, true, 1), (110, true, 6), (111, false, 18), (112, false, 138), (113, false, 27), (114, false, 38), (115, false, 159)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse0)
    (cert := [(0, true, 15), (1, true, 2), (5, true, 15), (7, true, 8), (8, true, 14), (9, true, 6), (10, true, 16), (11, true, 14), (15, true, 1), (17, true, 14), (20, true, 1), (23, true, 14), (24, true, 1), (30, true, 1), (33, true, 1), (34, true, 1), (35, true, 44), (38, true, 14), (39, true, 14), (42, true, 1), (44, true, 248), (47, true, 14), (48, true, 1), (50, true, 14), (53, true, 44), (54, true, 1), (55, true, 1), (57, true, 1), (58, true, 1), (60, true, 11), (61, true, 14), (62, true, 14), (63, true, 2), (64, true, 14), (66, true, 44), (68, true, 14), (69, true, 14), (70, true, 2), (71, true, 1), (73, true, 15), (74, true, 15), (79, true, 14), (81, true, 44), (83, true, 1), (87, true, 44), (91, true, 74), (93, true, 1), (94, true, 9), (96, true, 6), (97, true, 1), (98, true, 1), (100, true, 14), (103, true, 7), (104, true, 8), (105, true, 1), (106, true, 15), (107, true, 12), (108, true, 1), (110, true, 11), (111, false, 14), (112, false, 44), (113, false, 14), (114, false, 44), (115, true, 14), (116, false, 1), (119, false, 248)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t3_sparse0)
    (cert := [(0, true, 7), (3, true, 6), (4, true, 6), (5, true, 10), (7, true, 7), (8, true, 10), (9, true, 3), (10, true, 7), (13, true, 1), (14, true, 2), (17, true, 3), (22, true, 3), (31, true, 1), (32, true, 2), (35, true, 99), (38, true, 7), (39, true, 3), (45, true, 7), (46, true, 3), (51, true, 17), (56, true, 3), (60, true, 10), (61, true, 10), (62, true, 4), (66, true, 17), (68, true, 10), (69, true, 4), (73, true, 7), (74, true, 7), (80, true, 17), (84, true, 7), (86, true, 7), (89, true, 31), (95, true, 3), (104, true, 7), (105, true, 7), (106, true, 10), (107, true, 7), (109, true, 3), (110, true, 10), (112, false, 99), (114, false, 17), (115, true, 7), (119, true, 7)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

