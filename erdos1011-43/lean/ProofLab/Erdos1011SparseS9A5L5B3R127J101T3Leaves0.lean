import ProofLab.Erdos1011SparseS9A5L5B3R127J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse0)
    (cert := [(0, true, 16), (5, true, 16), (6, true, 16), (7, true, 16), (10, true, 16), (11, true, 16), (12, true, 16), (13, true, 80), (17, true, 8), (18, true, 8), (20, true, 8), (40, true, 352), (42, true, 8), (43, true, 8), (45, true, 8), (62, true, 96), (70, true, 52), (71, true, 52), (73, true, 14), (74, true, 59), (75, true, 59), (78, true, 37), (79, true, 53), (82, true, 15), (83, true, 15), (84, true, 74), (85, true, 7), (86, true, 23), (90, true, 96), (98, true, 96), (104, true, 16), (105, true, 80), (109, true, 16), (110, true, 16), (111, true, 16), (112, true, 16), (113, true, 16), (114, true, 16), (116, true, 8), (117, true, 40), (118, true, 16), (119, true, 16), (122, true, 16), (127, false, 96), (131, false, 352)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse0)
    (cert := [(0, true, 1860), (4, true, 595), (8, true, 465), (9, true, 775), (10, true, 2300), (11, true, 1835), (12, true, 1525), (13, true, 920), (14, true, 155), (15, true, 155), (16, true, 155), (17, true, 1610), (18, true, 1610), (19, true, 155), (20, true, 1610), (21, true, 155), (22, true, 155), (23, true, 155), (24, true, 155), (25, true, 155), (26, true, 155), (27, true, 155), (28, true, 155), (29, true, 155), (30, true, 50), (31, true, 105), (32, true, 155), (34, true, 155), (35, true, 155), (36, true, 155), (41, true, 2300), (42, true, 1610), (43, true, 1610), (44, true, 155), (45, true, 1610), (46, true, 3140), (50, true, 155), (51, true, 155), (52, true, 155), (53, true, 155), (54, true, 155), (55, true, 155), (56, true, 155), (57, true, 155), (58, true, 155), (59, true, 155), (60, true, 130), (61, true, 25), (63, true, 460), (64, true, 460), (65, true, 2300), (66, true, 155), (67, true, 155), (68, true, 155), (69, true, 155), (70, true, 339), (71, true, 4244), (72, true, 247), (74, true, 1104), (75, true, 1104), (76, true, 2622), (77, true, 155), (78, true, 414), (79, true, 2869), (80, true, 765), (82, true, 845), (83, true, 3985), (86, true, 3220), (88, true, 155), (89, true, 1380), (91, true, 1840), (92, true, 155), (93, true, 155), (94, true, 155), (95, true, 155), (96, true, 155), (97, true, 920), (99, true, 2300), (100, true, 155), (101, true, 155), (102, true, 155), (103, true, 155), (106, true, 920), (107, true, 2300), (108, true, 155), (111, true, 2300), (112, true, 920), (115, true, 155), (116, true, 1610), (118, true, 2455), (119, true, 2455), (120, true, 2455), (121, true, 2455), (122, true, 2455), (123, true, 2300), (124, true, 155), (127, false, 3220), (128, false, 155), (131, true, 2300), (132, false, 3140)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], some (1 : Int), none⟩, ⟨[(357, (1 : Int))], none, some (0 : Int)⟩, ⟨[(374, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse0)
    (cert := [(0, true, 50), (1, true, 50), (2, true, 50), (3, true, 50), (10, true, 50), (11, true, 50), (12, true, 50), (13, true, 20), (17, true, 6), (18, true, 6), (20, true, 6), (41, true, 50), (42, true, 6), (43, true, 6), (45, true, 6), (47, true, 50), (48, true, 18), (49, true, 44), (63, true, 10), (64, true, 10), (65, true, 50), (70, true, 44), (71, true, 14), (72, true, 18), (74, true, 44), (75, true, 32), (81, true, 12), (82, true, 44), (84, true, 32), (87, true, 12), (89, true, 30), (91, true, 40), (97, true, 20), (99, true, 50), (106, true, 20), (107, true, 50), (111, true, 50), (112, true, 20), (116, true, 6), (117, true, 29), (120, true, 50), (121, true, 50), (122, true, 50), (123, true, 50), (127, false, 70), (131, true, 50), (132, true, 112)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s9a5l5_R127J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 9 5 5 57 16 0 127 101 3 ++ [⟨[(325, (1 : Int))], some (1 : Int), none⟩, ⟨[(328, (1 : Int))], some (1 : Int), none⟩, ⟨[(329, (1 : Int))], some (1 : Int), none⟩, ⟨[(332, (1 : Int))], some (1 : Int), none⟩, ⟨[(340, (1 : Int))], some (1 : Int), none⟩, ⟨[(344, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s9a5l5_R127J101t3_sparse0)
    (cert := [(33, true, 1), (37, true, 1), (38, true, 1), (39, true, 1), (120, true, 1), (121, true, 1), (122, true, 1), (126, false, 1), (130, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s9a5l5_R127J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

