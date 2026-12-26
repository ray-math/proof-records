import ProofLab.Erdos1011SparseS8L5KeyR63J37T4R63J37T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse0)
    (cert := [(0, true, 5), (5, true, 7), (9, true, 5), (11, true, 7), (12, true, 2), (13, true, 15), (14, true, 2), (18, true, 2), (24, true, 2), (26, true, 1), (27, true, 1), (31, true, 106), (36, true, 2), (44, true, 2), (46, true, 22), (50, true, 2), (54, true, 7), (55, true, 7), (56, true, 6), (59, true, 22), (62, true, 7), (63, true, 7), (64, true, 1), (68, true, 5), (69, true, 5), (74, true, 22), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 5), (82, true, 1), (83, true, 41), (88, true, 2), (96, true, 10), (97, true, 5), (98, true, 7), (99, true, 5), (101, true, 2), (102, false, 22), (105, false, 106)])
    (bcert := [(300, false, 5), (308, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse0)
    (cert := [(0, true, 7), (2, true, 4), (3, true, 22), (5, true, 29), (7, true, 4), (8, true, 28), (9, true, 2), (10, true, 16), (11, true, 28), (12, true, 26), (16, true, 1), (17, true, 16), (19, true, 7), (20, true, 1), (21, true, 4), (22, true, 16), (23, true, 4), (25, true, 1), (26, true, 1), (28, true, 1), (30, true, 1), (32, true, 28), (33, true, 110), (37, true, 16), (38, true, 1), (39, true, 4), (41, true, 16), (42, true, 4), (45, true, 1), (48, true, 12), (49, true, 1), (50, true, 1), (51, true, 1), (53, true, 1), (55, true, 44), (60, true, 12), (62, true, 21), (63, true, 12), (64, true, 11), (65, true, 1), (67, true, 32), (68, true, 13), (69, true, 13), (70, true, 18), (71, true, 18), (72, true, 14), (73, true, 12), (77, true, 1), (78, true, 12), (82, true, 12), (85, true, 28), (87, true, 1), (88, true, 1), (89, true, 1), (91, true, 1), (93, true, 2), (95, true, 12), (97, true, 29), (98, true, 29), (99, true, 28), (100, true, 1), (102, false, 12), (103, false, 1), (105, true, 28), (106, false, 126)])
    (bcert := [(172, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse0)
    (cert := [(0, true, 9), (4, true, 2), (5, true, 9), (6, true, 2), (9, true, 2), (11, true, 6), (12, true, 6), (13, true, 16), (15, true, 1), (20, true, 1), (25, true, 1), (26, true, 1), (28, true, 1), (29, true, 1), (32, true, 8), (35, true, 104), (38, true, 1), (45, true, 1), (47, true, 24), (49, true, 1), (50, true, 1), (51, true, 1), (52, true, 1), (54, true, 8), (55, true, 8), (60, true, 8), (61, true, 16), (62, true, 8), (63, true, 8), (64, true, 3), (65, true, 1), (68, true, 9), (69, true, 9), (70, true, 6), (73, true, 8), (75, true, 8), (76, true, 8), (77, true, 1), (79, true, 24), (84, true, 48), (87, true, 1), (88, true, 1), (89, true, 1), (90, true, 1), (96, true, 12), (97, true, 9), (98, true, 9), (99, true, 6), (100, true, 1), (102, false, 24), (103, false, 1), (105, true, 8), (107, false, 104)])
    (bcert := [(294, false, 8), (300, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R63J37t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 63 37 4 ++ [⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R63J37t4_sparse0)
    (cert := [(1, true, 2), (4, true, 1), (11, true, 2), (12, true, 2), (13, true, 8), (17, true, 1), (19, true, 1), (22, true, 1), (34, true, 1), (37, true, 1), (40, true, 9), (43, true, 46), (48, true, 10), (54, true, 1), (55, true, 1), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 1), (66, true, 2), (69, true, 11), (71, true, 2), (76, true, 10), (81, true, 10), (85, true, 2), (86, true, 18), (88, true, 1), (92, true, 1), (94, true, 1), (96, true, 4), (98, true, 2), (99, true, 1), (102, false, 10), (108, false, 10), (110, false, 46)])
    (bcert := [(294, false, 7), (300, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R63J37t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

