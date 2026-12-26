import ProofLab.Erdos1011SparseS10A6L5StarKeyR63J37T2R63J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R63J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R63J37t2_sparse0)
    (cert := [(0, true, 7), (1, true, 7), (4, true, 7), (5, true, 7), (10, true, 7), (13, true, 7), (14, true, 23), (15, true, 7), (16, true, 7), (17, true, 1), (18, true, 7), (19, true, 7), (20, true, 1), (57, true, 7), (58, true, 7), (59, true, 7), (60, true, 7), (62, true, 2), (67, true, 6), (68, true, 7), (69, true, 7), (70, true, 7), (71, true, 3), (72, true, 7), (73, true, 7), (74, true, 7), (75, true, 7), (78, true, 2), (81, true, 7), (82, true, 7), (83, true, 7), (84, true, 7), (86, true, 2), (88, true, 7), (91, true, 2), (92, true, 7), (93, true, 7), (94, true, 7), (96, true, 7), (99, true, 4), (100, true, 7), (101, true, 5), (102, true, 7), (103, true, 15), (107, true, 7), (109, false, 30), (110, false, 30), (111, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R63J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], some (1 : Int), none⟩, ⟨[(1033, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R63J37t2_sparse0)
    (cert := [(0, true, 8), (1, true, 8), (4, true, 8), (5, true, 8), (10, true, 8), (13, true, 8), (14, true, 32), (15, true, 6), (45, true, 8), (46, true, 8), (47, true, 8), (48, true, 8), (49, true, 8), (50, true, 8), (51, true, 8), (52, true, 8), (53, true, 8), (54, true, 8), (55, true, 8), (56, true, 8), (57, true, 8), (58, true, 8), (59, true, 8), (60, true, 8), (62, true, 8), (65, true, 2), (68, true, 4), (72, true, 8), (73, true, 8), (74, true, 8), (75, true, 8), (78, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 8), (85, true, 8), (89, true, 6), (95, true, 4), (97, true, 2), (103, true, 3), (105, true, 17), (107, true, 8), (109, false, 6), (110, false, 6), (111, true, 90)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R63J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], some (1 : Int), none⟩, ⟨[(969, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R63J37t2_sparse0)
    (cert := [(2, true, 24), (4, true, 30), (5, true, 30), (6, true, 30), (7, true, 24), (8, true, 6), (11, true, 30), (13, true, 30), (14, true, 100), (19, true, 6), (33, true, 30), (34, true, 30), (35, true, 30), (36, true, 30), (37, true, 30), (38, true, 30), (39, true, 30), (40, true, 30), (41, true, 30), (42, true, 30), (43, true, 30), (44, true, 30), (51, true, 6), (57, true, 30), (59, true, 30), (60, true, 30), (61, true, 10), (63, true, 30), (66, true, 6), (72, true, 30), (74, true, 30), (75, true, 30), (76, true, 10), (80, true, 30), (81, true, 30), (82, true, 30), (83, true, 30), (84, true, 30), (85, true, 10), (90, true, 6), (98, true, 6), (103, true, 3), (105, true, 62), (106, true, 30), (107, true, 6), (108, true, 30), (109, false, 6), (110, true, 354)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a6l5star_R63J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 6 73 19 2 63 37 2 ++ [⟨[(841, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a6l5star_R63J37t2_sparse0)
    (cert := [(0, true, 6), (3, true, 5), (4, true, 6), (5, true, 6), (7, true, 5), (9, true, 1), (10, true, 6), (12, true, 6), (13, true, 6), (14, true, 20), (20, true, 1), (21, true, 6), (22, true, 6), (23, true, 6), (24, true, 6), (25, true, 6), (26, true, 6), (27, true, 6), (28, true, 6), (29, true, 6), (30, true, 6), (31, true, 6), (32, true, 6), (40, true, 1), (52, true, 1), (57, true, 6), (58, true, 6), (60, true, 6), (62, true, 4), (64, true, 4), (67, true, 1), (72, true, 6), (73, true, 6), (75, true, 6), (77, true, 2), (79, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (87, true, 2), (91, true, 1), (99, true, 1), (104, true, 1), (105, true, 12), (106, true, 6), (107, true, 1), (109, true, 71)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a6l5star_R63J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

