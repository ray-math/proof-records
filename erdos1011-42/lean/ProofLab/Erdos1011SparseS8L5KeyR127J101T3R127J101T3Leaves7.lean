import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse7

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse7)
    (cert := [(0, true, 48), (4, true, 70), (6, true, 76), (7, true, 84), (9, true, 6), (11, true, 28), (13, true, 6), (16, true, 28), (19, true, 6), (22, true, 48), (23, true, 48), (24, true, 28), (26, true, 70), (27, true, 84), (28, true, 42), (30, true, 42), (31, true, 6), (34, true, 126), (36, true, 216), (37, true, 168), (41, true, 68), (46, true, 6), (50, true, 14), (51, true, 14), (58, true, 6), (62, true, 28), (66, true, 8), (67, true, 34), (70, true, 36), (72, true, 12), (76, true, 30), (77, true, 12), (79, true, 28), (81, true, 42), (82, true, 42), (83, true, 21), (87, true, 70), (88, true, 70), (89, true, 42), (90, true, 42), (91, true, 76), (92, true, 42), (93, true, 6), (96, true, 28), (108, true, 96), (109, true, 70), (110, true, 42), (111, true, 132), (112, true, 68), (113, false, 322)])
    (bcert := [(102, false, 42), (108, false, 42), (110, false, 8), (116, false, 42), (236, false, 42)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse7)
    (cert := [(0, true, 42), (2, true, 20), (4, true, 18), (5, true, 18), (6, true, 10), (7, true, 10), (8, true, 6), (9, true, 6), (10, true, 12), (12, true, 12), (14, true, 12), (18, true, 12), (20, true, 6), (21, true, 6), (22, true, 30), (23, true, 30), (26, true, 29), (27, true, 19), (28, true, 29), (29, true, 135), (32, true, 13), (35, true, 39), (36, true, 23), (38, true, 20), (40, true, 8), (41, true, 41), (45, true, 1), (47, true, 13), (49, true, 12), (56, true, 1), (59, true, 13), (61, true, 12), (67, true, 18), (69, true, 1), (73, true, 18), (78, true, 12), (82, true, 5), (84, true, 5), (86, true, 4), (87, true, 30), (88, true, 30), (89, true, 30), (90, true, 30), (91, true, 42), (92, true, 18), (93, true, 12), (94, true, 11), (95, true, 1), (108, true, 60), (109, true, 29), (110, true, 29), (112, true, 41), (114, false, 158)])
    (bcert := [(102, false, 5), (108, false, 5), (116, false, 5), (230, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse7)
    (cert := [(0, true, 4), (1, true, 2), (2, true, 4), (3, true, 2), (4, true, 14), (10, true, 4), (14, true, 4), (17, true, 14), (20, true, 4), (22, true, 14), (23, true, 14), (26, true, 14), (27, true, 14), (28, true, 14), (30, true, 14), (31, true, 4), (33, true, 10), (34, true, 4), (36, true, 14), (38, true, 18), (40, true, 4), (43, true, 14), (44, true, 4), (46, true, 4), (48, true, 4), (52, true, 70), (54, true, 14), (55, true, 4), (57, true, 4), (60, true, 4), (64, true, 14), (65, true, 14), (67, true, 28), (68, true, 4), (70, true, 6), (71, true, 2), (72, true, 10), (75, true, 4), (82, true, 14), (85, true, 7), (87, true, 16), (88, true, 18), (89, true, 18), (90, true, 16), (91, true, 18), (92, true, 14), (95, true, 4), (108, true, 28), (109, true, 14), (110, true, 14), (113, true, 8), (115, false, 70)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse7)
    (cert := [(0, true, 2), (2, true, 2), (4, true, 2), (10, true, 2), (11, true, 2), (14, true, 2), (15, true, 4), (20, true, 2), (23, true, 4), (25, true, 2), (26, true, 2), (28, true, 1), (30, true, 1), (38, true, 6), (39, true, 14), (40, true, 1), (41, true, 14), (42, true, 12), (48, true, 1), (51, true, 1), (53, true, 2), (60, true, 1), (63, true, 1), (74, true, 1), (80, true, 1), (87, true, 4), (88, true, 4), (89, true, 2), (90, true, 2), (91, true, 4), (97, true, 1), (98, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (102, true, 1), (103, true, 1), (104, true, 1), (105, true, 1), (106, true, 1), (107, true, 1), (108, true, 4), (109, true, 2), (110, true, 1), (112, true, 14), (113, true, 21), (114, true, 1), (115, true, 2), (117, false, 6), (118, false, 12)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1348, false, 1), (1349, false, 1), (1350, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

