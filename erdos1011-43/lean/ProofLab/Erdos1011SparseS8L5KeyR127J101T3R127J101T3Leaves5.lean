import ProofLab.Erdos1011SparseS8L5KeyR127J101T3R127J101T3Sparse5

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse5)
    (cert := [(0, true, 8), (1, true, 2), (3, true, 2), (4, true, 8), (8, true, 2), (9, true, 2), (16, true, 2), (18, true, 2), (20, true, 8), (21, true, 8), (26, true, 2), (30, true, 2), (31, true, 7), (32, true, 6), (33, true, 7), (34, true, 6), (35, true, 1), (36, true, 4), (37, true, 1), (38, true, 1), (39, true, 6), (40, true, 8), (42, true, 2), (43, true, 8), (44, true, 6), (45, true, 1), (48, true, 1), (49, true, 1), (50, true, 2), (51, true, 1), (53, true, 1), (55, true, 1), (59, true, 6), (61, true, 1), (65, true, 1), (68, true, 1), (69, true, 3), (70, true, 8), (71, true, 8), (72, true, 6), (73, true, 6), (74, true, 10), (75, true, 6), (76, true, 1), (77, true, 1), (78, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (84, true, 1), (85, true, 1), (88, true, 1), (91, true, 1), (92, true, 1), (99, true, 1), (100, true, 1), (101, true, 1), (103, true, 1), (108, true, 7), (110, true, 4), (111, true, 7), (112, true, 8), (113, true, 2), (117, true, 16), (118, true, 6)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1300, false, 1), (1316, false, 1), (1332, false, 1), (1348, false, 1), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse5)
    (cert := [(3, true, 3), (4, true, 3), (8, true, 3), (14, true, 12), (15, true, 2), (24, true, 10), (27, true, 3), (31, true, 1), (33, true, 1), (34, true, 1), (40, true, 2), (41, true, 1), (42, true, 1), (43, true, 1), (48, true, 2), (50, true, 1), (53, true, 2), (66, true, 2), (70, true, 3), (71, true, 3), (74, true, 13), (76, true, 1), (80, true, 2), (84, true, 2), (91, true, 2), (101, true, 1), (102, true, 1), (103, true, 1), (106, false, 10), (108, true, 1), (110, true, 4), (111, true, 1), (112, true, 1), (113, true, 1), (114, true, 1), (116, true, 12), (117, false, 5)])
    (bcert := [(1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1316, false, 1), (1317, false, 1), (1348, false, 1), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf22 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], some (1 : Int), none⟩, ⟨[(180, (1 : Int))], none, some (0 : Int)⟩, ⟨[(182, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse5)
    (cert := [(0, true, 27), (3, true, 32), (4, true, 21), (5, true, 20), (6, true, 6), (8, true, 4), (9, true, 2), (10, true, 5), (11, true, 17), (16, true, 36), (17, true, 49), (19, true, 6), (21, true, 5), (22, true, 5), (23, true, 12), (24, true, 26), (27, true, 6), (29, true, 2), (31, true, 4), (32, true, 18), (33, true, 21), (34, true, 18), (36, true, 7), (37, true, 6), (38, true, 5), (39, true, 18), (40, true, 26), (42, true, 3), (43, true, 24), (46, true, 3), (48, true, 1), (49, true, 2), (50, true, 22), (51, true, 4), (52, true, 5), (56, true, 3), (57, true, 18), (60, true, 4), (61, true, 4), (62, true, 9), (63, true, 2), (66, true, 3), (67, true, 2), (69, true, 9), (70, true, 28), (71, true, 25), (72, true, 25), (73, true, 28), (74, true, 49), (75, true, 18), (76, true, 3), (79, true, 3), (80, true, 1), (81, true, 2), (82, true, 4), (83, true, 5), (86, true, 3), (87, true, 4), (88, true, 4), (89, true, 9), (90, true, 2), (91, true, 3), (92, true, 2), (94, true, 1), (95, true, 3), (96, true, 2), (97, true, 1), (98, true, 2), (104, true, 1), (105, true, 2), (106, false, 28), (108, true, 4), (110, true, 11), (111, true, 21), (112, true, 24), (113, true, 22), (115, false, 24), (117, true, 85)])
    (bcert := [(1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 1), (1260, false, 3), (1268, false, 3), (1270, false, 2), (1284, false, 3), (1285, false, 3), (1286, false, 3), (1288, false, 1), (1289, false, 1), (1316, false, 3), (1320, false, 2), (1332, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R127J101t3_leaf23 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 127 101 3 ++ [⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(174, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R127J101t3_sparse5)
    (cert := [(0, true, 24), (1, true, 20), (2, true, 10), (4, true, 38), (5, true, 30), (7, true, 12), (12, true, 30), (13, true, 30), (17, true, 12), (25, true, 2), (28, true, 10), (31, true, 34), (32, true, 30), (34, true, 30), (36, true, 22), (37, true, 4), (38, true, 4), (39, true, 30), (40, true, 30), (42, true, 4), (43, true, 34), (47, true, 8), (50, true, 34), (54, true, 8), (58, true, 30), (64, true, 8), (69, true, 15), (70, true, 42), (71, true, 42), (72, true, 34), (73, true, 34), (74, true, 42), (75, true, 30), (76, true, 4), (80, true, 8), (84, true, 8), (91, true, 8), (93, true, 4), (101, true, 4), (102, true, 4), (108, true, 34), (110, true, 4), (112, true, 34), (113, true, 34), (115, true, 60)])
    (bcert := [(1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 4), (1316, false, 4), (1317, false, 4), (1348, false, 4), (1349, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R127J101t3_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

