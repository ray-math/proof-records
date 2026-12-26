import ProofLab.Erdos1011SparseS9A5L5B1R63J37T2Sparse4

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse4)
    (cert := [(2, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 4), (19, true, 2), (20, true, 2), (21, true, 2), (31, true, 26), (35, true, 2), (36, true, 2), (37, true, 2), (44, true, 6), (55, true, 6), (57, true, 2), (58, true, 2), (60, true, 2), (65, true, 6), (66, true, 2), (67, true, 2), (69, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (78, true, 2), (79, true, 2), (80, true, 2), (81, true, 6), (88, true, 3), (89, true, 2), (92, true, 6), (94, false, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse4)
    (cert := [(0, true, 24), (1, true, 24), (2, true, 24), (8, true, 24), (9, true, 24), (11, true, 24), (12, true, 36), (13, true, 5), (16, true, 5), (18, true, 5), (20, true, 12), (22, true, 24), (23, true, 24), (32, true, 24), (33, true, 240), (35, true, 24), (36, true, 24), (37, true, 24), (38, true, 5), (40, true, 5), (41, true, 5), (46, true, 60), (47, true, 5), (50, true, 5), (51, true, 5), (56, true, 60), (57, true, 19), (58, true, 14), (60, true, 19), (61, true, 13), (62, true, 24), (63, true, 12), (64, true, 24), (66, true, 24), (67, true, 19), (68, true, 14), (69, true, 8), (71, true, 19), (72, true, 19), (73, true, 24), (75, true, 3), (80, true, 60), (83, true, 60), (86, true, 5), (88, true, 25), (89, true, 24), (90, true, 24), (92, true, 72), (94, true, 24), (95, false, 240)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf18 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(360, (1 : Int))], none, some (0 : Int)⟩, ⟨[(388, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse4)
    (cert := [(0, true, 84), (1, true, 84), (2, true, 60), (3, true, 84), (9, true, 84), (11, true, 84), (13, true, 30), (14, true, 24), (16, true, 54), (17, true, 6), (18, true, 48), (19, true, 28), (20, true, 28), (23, true, 14), (32, true, 84), (34, true, 84), (35, true, 84), (36, true, 84), (37, true, 84), (38, true, 54), (40, true, 54), (41, true, 54), (43, true, 56), (45, true, 14), (47, true, 54), (49, true, 24), (50, true, 30), (51, true, 54), (53, true, 56), (54, true, 14), (57, true, 30), (59, true, 84), (60, true, 12), (61, true, 12), (64, true, 70), (66, true, 84), (67, true, 6), (69, true, 48), (70, true, 24), (71, true, 30), (72, true, 24), (73, true, 84), (76, true, 24), (78, true, 70), (82, true, 70), (84, true, 5), (85, true, 7), (86, true, 30), (90, true, 84), (91, true, 24), (92, true, 252), (94, true, 84), (95, true, 84)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R63J37t2_leaf19 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 63 37 2 ++ [⟨[(421, (1 : Int))], none, some (0 : Int)⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R63J37t2_sparse4)
    (cert := [(2, true, 4), (3, true, 4), (4, true, 4), (5, true, 4), (9, true, 4), (11, true, 4), (13, true, 2), (15, true, 2), (17, true, 2), (19, true, 2), (24, true, 4), (25, true, 4), (26, true, 4), (27, true, 2), (28, true, 4), (29, true, 4), (30, true, 4), (35, true, 4), (36, true, 4), (37, true, 2), (39, true, 2), (40, true, 2), (42, true, 2), (44, true, 2), (48, true, 2), (50, true, 2), (52, true, 2), (56, true, 2), (57, true, 4), (58, true, 2), (65, true, 2), (66, true, 2), (67, true, 4), (74, true, 2), (75, true, 4), (77, true, 2), (83, true, 2), (86, true, 1), (87, true, 1), (90, true, 4), (92, true, 10), (93, true, 26)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R63J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

