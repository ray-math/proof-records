import ProofLab.Erdos1011SparseS10A7L5EdgeB1R127J101T4Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t4_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 8), (3, true, 8), (4, true, 8), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 8), (10, true, 12), (11, true, 8), (12, true, 8), (13, true, 8), (14, true, 16), (15, true, 8), (16, true, 8), (17, true, 140), (18, true, 8), (19, true, 3), (21, true, 3), (23, true, 3), (24, true, 8), (25, true, 8), (27, true, 4), (28, true, 8), (34, true, 132), (36, true, 3), (39, true, 3), (40, true, 3), (41, true, 20), (44, true, 3), (47, true, 3), (49, true, 3), (52, true, 20), (54, true, 5), (55, true, 2), (56, true, 8), (59, true, 8), (60, true, 8), (61, true, 2), (62, true, 8), (63, true, 5), (65, true, 8), (66, true, 2), (67, true, 13), (68, true, 20), (72, true, 20), (77, true, 20), (78, true, 8), (79, true, 4), (80, true, 8), (83, true, 40), (85, true, 3), (87, true, 7), (88, true, 8), (89, true, 140), (90, true, 8), (93, false, 8), (95, false, 132)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t4_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩, ⟨[(677, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 48), (3, true, 48), (4, true, 48), (5, true, 48), (6, true, 48), (7, true, 48), (8, true, 48), (9, true, 48), (10, true, 16), (11, true, 48), (12, true, 48), (13, true, 48), (14, true, 96), (15, true, 48), (16, true, 48), (17, true, 48), (18, true, 48), (19, true, 32), (20, true, 16), (21, true, 16), (23, true, 32), (27, true, 22), (28, true, 48), (35, true, 48), (36, true, 32), (39, true, 32), (40, true, 32), (42, true, 22), (44, true, 16), (46, true, 16), (47, true, 32), (49, true, 16), (50, true, 16), (51, true, 22), (54, true, 16), (56, true, 48), (59, true, 32), (60, true, 32), (62, true, 48), (63, true, 16), (65, true, 48), (67, true, 48), (69, true, 4), (70, true, 4), (71, true, 14), (73, true, 22), (76, true, 22), (79, true, 22), (81, true, 48), (82, true, 4), (84, true, 34), (85, true, 11), (86, true, 21), (88, true, 48), (89, true, 48), (90, true, 48), (93, false, 48), (95, true, 48)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t4_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], some (1 : Int), none⟩, ⟨[(664, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(14, true, 1), (28, true, 1), (32, true, 1), (33, true, 1), (93, false, 1), (94, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s10a7l5edge_R127J101t4_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 10 5 7 73 15 1 127 101 4 ++ [⟨[(660, (1 : Int))], none, some (0 : Int)⟩, ⟨[(664, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s10a7l5edge_R127J101t4_sparse0)
    (cert := [(0, true, 4), (1, true, 4), (2, true, 4), (6, true, 4), (7, true, 70), (8, true, 4), (9, true, 4), (10, true, 6), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 70), (15, true, 4), (16, true, 4), (17, true, 4), (19, true, 2), (22, true, 2), (23, true, 2), (25, true, 2), (26, true, 4), (27, true, 4), (29, true, 62), (30, true, 60), (31, true, 66), (37, true, 2), (38, true, 2), (40, true, 2), (43, true, 10), (45, true, 2), (48, true, 2), (49, true, 2), (53, true, 10), (54, true, 4), (55, true, 2), (57, true, 2), (58, true, 4), (60, true, 4), (61, true, 4), (64, true, 4), (65, true, 4), (67, true, 8), (71, true, 10), (74, true, 10), (75, true, 4), (76, true, 2), (77, true, 4), (80, true, 10), (84, true, 20), (85, true, 2), (87, true, 3), (88, true, 4), (90, true, 70), (91, true, 4), (92, true, 4), (93, true, 122), (94, false, 66)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s10a7l5edge_R127J101t4_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

