import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse6

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf24 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse6)
    (cert := [(0, true, 44), (1, true, 22), (2, true, 76), (3, true, 72), (6, true, 6), (8, true, 36), (9, true, 4), (11, true, 4), (12, true, 36), (13, true, 4), (14, true, 4), (15, true, 42), (18, true, 36), (19, true, 4), (21, true, 72), (22, true, 72), (24, true, 4), (25, true, 630), (27, true, 42), (30, true, 36), (31, true, 42), (33, true, 8), (35, true, 12), (36, true, 30), (38, true, 42), (39, true, 40), (40, true, 2), (44, true, 36), (45, true, 4), (46, true, 78), (50, true, 8), (52, true, 44), (54, true, 8), (57, true, 4), (61, true, 36), (62, true, 4), (63, true, 78), (67, true, 8), (69, true, 44), (71, true, 8), (75, true, 4), (79, true, 78), (82, true, 4), (85, true, 22), (86, true, 20), (87, true, 120), (92, true, 8), (94, true, 86), (97, true, 8), (101, true, 4), (104, true, 36), (106, true, 6), (109, true, 21), (110, true, 2), (111, true, 44), (112, true, 80), (113, true, 80), (114, true, 80), (115, true, 36), (117, true, 4), (118, true, 4), (119, true, 36), (120, true, 144), (121, false, 630)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf25 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse6)
    (cert := [(0, true, 52), (2, true, 18), (3, true, 36), (6, true, 6), (10, true, 6), (11, true, 10), (13, true, 6), (14, true, 10), (17, true, 42), (20, true, 6), (21, true, 36), (22, true, 36), (24, true, 10), (26, true, 36), (27, true, 42), (28, true, 256), (31, true, 42), (32, true, 6), (34, true, 28), (35, true, 10), (36, true, 4), (38, true, 42), (39, true, 42), (41, true, 10), (47, true, 42), (49, true, 6), (53, true, 6), (54, true, 6), (56, true, 10), (57, true, 10), (59, true, 10), (64, true, 42), (66, true, 6), (70, true, 6), (72, true, 6), (74, true, 10), (75, true, 10), (77, true, 10), (80, true, 26), (81, true, 16), (84, true, 42), (88, true, 84), (91, true, 6), (93, true, 30), (95, true, 18), (98, true, 6), (100, true, 10), (101, true, 10), (104, true, 52), (109, true, 21), (110, true, 52), (111, true, 52), (112, true, 10), (113, true, 52), (114, true, 52), (115, true, 36), (116, true, 10), (118, true, 6), (120, true, 72), (121, true, 36), (122, false, 256)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse6)
    (cert := [(0, true, 50), (3, true, 30), (4, true, 6), (5, true, 30), (7, true, 30), (11, true, 20), (14, true, 20), (15, true, 6), (21, true, 24), (23, true, 10), (24, true, 10), (26, true, 30), (27, true, 50), (29, true, 30), (31, true, 50), (34, true, 50), (37, true, 302), (40, true, 78), (42, true, 20), (48, true, 6), (55, true, 20), (58, true, 20), (60, true, 20), (65, true, 6), (73, true, 20), (76, true, 20), (78, true, 20), (81, true, 6), (85, true, 6), (89, true, 18), (90, true, 18), (93, true, 30), (98, true, 24), (99, true, 20), (103, true, 44), (105, true, 50), (107, true, 9), (108, true, 6), (110, true, 44), (111, true, 50), (112, true, 50), (113, true, 50), (114, true, 50), (115, true, 30), (116, true, 20), (120, true, 24), (121, true, 30), (122, true, 30), (123, false, 356)])
    (bcert := [(102, false, 24), (108, false, 24), (110, false, 48), (116, false, 24), (118, false, 18), (230, false, 4), (236, false, 4), (238, false, 28)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse6)
    (cert := [(0, true, 7), (2, true, 1), (3, true, 6), (4, true, 4), (5, true, 1), (11, true, 1), (14, true, 1), (16, true, 6), (21, true, 2), (22, true, 5), (23, true, 1), (26, true, 6), (27, true, 6), (29, true, 6), (31, true, 6), (32, true, 1), (34, true, 6), (38, true, 7), (39, true, 6), (43, true, 30), (45, true, 1), (48, true, 6), (49, true, 1), (51, true, 1), (54, true, 1), (57, true, 1), (62, true, 1), (65, true, 6), (66, true, 1), (68, true, 1), (71, true, 1), (75, true, 1), (80, true, 6), (83, true, 1), (85, true, 6), (89, true, 12), (91, true, 1), (93, true, 3), (95, true, 4), (96, true, 1), (102, true, 1), (106, true, 6), (109, true, 3), (110, true, 7), (111, true, 1), (112, true, 7), (113, true, 7), (114, true, 7), (115, true, 6), (117, true, 1), (120, true, 7), (121, true, 6), (122, true, 6), (123, true, 1), (124, false, 30)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

