import ProofLab.Erdos1011SparseS9A5L5B1R63J37T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t3_sparse0)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (9, true, 1), (11, true, 1), (12, true, 3), (19, true, 1), (20, true, 1), (21, true, 1), (24, true, 1), (32, true, 15), (45, true, 4), (56, true, 4), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 1), (66, true, 4), (69, true, 1), (70, true, 1), (71, true, 1), (73, true, 1), (74, true, 1), (75, true, 1), (76, true, 1), (77, true, 1), (81, true, 4), (86, true, 1), (87, true, 1), (88, true, 1), (89, true, 1), (92, true, 2), (94, true, 1), (96, false, 15)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t3_sparse0)
    (cert := [(1, true, 4), (3, true, 4), (5, true, 4), (7, true, 4), (8, true, 2), (9, true, 4), (10, true, 4), (11, true, 4), (12, true, 10), (20, true, 4), (21, true, 4), (22, true, 4), (23, true, 2), (33, true, 4), (34, true, 58), (46, true, 14), (57, true, 14), (59, true, 4), (60, true, 4), (61, true, 2), (62, true, 4), (68, true, 14), (69, true, 4), (70, true, 4), (72, true, 2), (73, true, 4), (74, true, 4), (75, true, 4), (76, true, 4), (77, true, 2), (80, true, 4), (82, true, 2), (83, true, 4), (84, true, 4), (87, true, 14), (92, true, 7), (93, true, 4), (96, true, 4), (97, false, 58)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t3_sparse0)
    (cert := [(1, true, 12), (3, true, 12), (5, true, 12), (7, true, 12), (9, true, 12), (11, true, 12), (12, true, 4), (13, true, 8), (15, true, 4), (17, true, 4), (18, true, 8), (20, true, 2), (23, true, 12), (33, true, 12), (35, true, 12), (36, true, 4), (38, true, 4), (39, true, 4), (40, true, 4), (41, true, 4), (43, true, 4), (44, true, 12), (47, true, 2), (49, true, 8), (50, true, 8), (53, true, 8), (55, true, 8), (58, true, 6), (60, true, 12), (61, true, 12), (65, true, 2), (67, true, 12), (69, true, 4), (70, true, 4), (71, true, 12), (73, true, 4), (75, true, 4), (76, true, 12), (77, true, 8), (83, true, 12), (84, true, 2), (85, true, 12), (89, true, 2), (90, true, 7), (91, true, 1), (93, true, 12), (96, true, 12), (97, true, 12)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 3 ++ [⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t3_sparse0)
    (cert := [(0, true, 204), (2, true, 204), (4, true, 204), (5, true, 204), (6, true, 204), (11, true, 204), (12, true, 12), (14, true, 108), (15, true, 96), (16, true, 12), (18, true, 108), (20, true, 170), (25, true, 204), (26, true, 204), (27, true, 96), (28, true, 204), (29, true, 204), (30, true, 204), (31, true, 204), (36, true, 12), (37, true, 96), (39, true, 108), (42, true, 96), (43, true, 12), (45, true, 170), (48, true, 108), (51, true, 72), (52, true, 36), (54, true, 108), (58, true, 170), (59, true, 192), (60, true, 96), (63, true, 36), (64, true, 68), (65, true, 34), (66, true, 34), (68, true, 34), (70, true, 192), (71, true, 132), (78, true, 192), (79, true, 132), (80, true, 136), (84, true, 34), (87, true, 170), (90, true, 85), (91, true, 23), (94, true, 204), (95, true, 1320)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

