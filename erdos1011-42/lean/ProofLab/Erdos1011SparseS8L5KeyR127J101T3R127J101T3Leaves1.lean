import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse1)
    (cert := [(0, true, 12), (1, true, 2), (4, true, 8), (5, true, 6), (6, true, 8), (7, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (15, true, 10), (17, true, 2), (20, true, 2), (21, true, 6), (22, true, 10), (23, true, 60), (25, true, 10), (27, true, 2), (28, true, 8), (29, true, 2), (30, true, 10), (31, true, 10), (32, true, 2), (34, true, 8), (36, true, 10), (38, true, 2), (41, true, 2), (43, true, 2), (45, true, 2), (47, true, 2), (48, true, 2), (49, true, 14), (52, true, 10), (54, true, 2), (57, true, 2), (59, true, 2), (61, true, 2), (63, true, 2), (64, true, 2), (65, true, 10), (67, true, 10), (71, true, 20), (73, true, 2), (74, true, 8), (77, true, 4), (80, true, 2), (82, true, 2), (86, true, 2), (87, true, 12), (91, true, 5), (92, true, 12), (93, true, 12), (94, true, 12), (95, true, 12), (96, true, 2), (97, true, 8), (98, true, 2), (99, true, 2), (102, false, 6), (103, false, 60), (104, false, 14), (105, true, 8)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse1)
    (cert := [(0, true, 44), (1, true, 6), (4, true, 32), (5, true, 32), (6, true, 26), (7, true, 6), (8, true, 6), (9, true, 6), (10, true, 6), (11, true, 6), (13, true, 38), (17, true, 6), (19, true, 6), (21, true, 188), (22, true, 38), (23, true, 68), (25, true, 38), (27, true, 6), (28, true, 32), (29, true, 6), (30, true, 38), (31, true, 38), (32, true, 6), (35, true, 38), (39, true, 6), (40, true, 6), (44, true, 6), (46, true, 6), (47, true, 6), (48, true, 6), (50, true, 32), (51, true, 38), (53, true, 6), (55, true, 6), (58, true, 6), (60, true, 6), (62, true, 6), (64, true, 6), (65, true, 38), (67, true, 38), (70, true, 76), (72, true, 6), (74, true, 20), (75, true, 24), (78, true, 6), (81, true, 6), (83, true, 2), (84, true, 2), (85, true, 2), (87, true, 44), (91, true, 19), (92, true, 44), (93, true, 6), (94, true, 44), (95, true, 44), (96, true, 44), (97, true, 32), (98, true, 6), (99, true, 6), (102, false, 188), (103, false, 68), (104, true, 32)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse1)
    (cert := [(0, true, 8), (4, true, 5), (5, true, 5), (6, true, 5), (7, true, 3), (8, true, 3), (10, true, 3), (14, true, 8), (16, true, 2), (17, true, 1), (21, true, 20), (22, true, 5), (24, true, 5), (25, true, 5), (26, true, 3), (28, true, 5), (29, true, 3), (30, true, 8), (31, true, 8), (33, true, 53), (37, true, 8), (39, true, 3), (42, true, 3), (44, true, 3), (51, true, 8), (54, true, 3), (55, true, 2), (56, true, 1), (58, true, 1), (59, true, 2), (66, true, 8), (68, true, 8), (70, true, 16), (72, true, 3), (76, true, 11), (79, true, 3), (90, true, 8), (91, true, 4), (92, true, 8), (93, true, 8), (94, true, 8), (96, true, 8), (97, true, 5), (99, true, 3), (102, false, 20), (103, true, 5), (106, false, 53)])
    (bcert := [(230, false, 3), (236, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (12, true, 2), (18, true, 1), (21, true, 8), (22, true, 2), (24, true, 2), (25, true, 2), (28, true, 2), (30, true, 2), (31, true, 2), (34, true, 2), (35, true, 2), (51, true, 2), (65, true, 2), (69, true, 2), (70, true, 4), (74, true, 2), (88, true, 1), (89, true, 1), (91, true, 1), (93, true, 2), (96, true, 3), (97, true, 2), (100, false, 1), (102, false, 8), (103, true, 2), (106, true, 2)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

