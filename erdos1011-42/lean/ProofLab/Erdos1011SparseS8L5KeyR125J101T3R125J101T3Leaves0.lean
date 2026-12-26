import ProofLab.Erdos1011SparseS8L5KeyR125J101T3R125J101T3Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 6), (2, true, 26), (3, true, 6), (4, true, 6), (5, true, 4), (7, true, 6), (11, true, 20), (12, true, 6), (13, true, 4), (18, true, 48), (22, true, 6), (23, true, 6), (24, true, 6), (26, true, 6), (32, true, 10), (37, true, 10), (44, true, 10), (47, true, 6), (48, true, 4), (49, true, 6), (51, true, 4), (52, true, 20), (56, true, 6), (57, true, 4), (58, true, 6), (60, true, 2), (61, true, 2), (64, true, 10), (67, true, 10), (69, true, 5), (73, true, 6), (74, true, 2), (75, true, 26), (76, true, 6), (77, true, 6), (98, false, 20), (99, false, 48)])
    (bcert := [(110, false, 10), (118, false, 4), (236, false, 4), (238, false, 8), (244, false, 4), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (13, true, 2), (19, true, 2), (20, true, 10), (22, true, 2), (26, true, 2), (28, true, 2), (33, true, 2), (38, true, 2), (46, true, 2), (48, true, 2), (49, true, 2), (53, true, 4), (56, true, 2), (59, true, 2), (63, true, 2), (66, true, 2), (69, true, 1), (72, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (99, true, 2), (100, false, 10)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (13, true, 2), (19, true, 2), (21, true, 2), (22, true, 2), (26, true, 2), (28, true, 2), (30, true, 12), (34, true, 2), (39, true, 2), (45, true, 2), (47, true, 2), (50, true, 2), (54, true, 4), (56, true, 2), (58, true, 2), (65, true, 2), (68, true, 2), (69, true, 1), (72, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (99, true, 2), (100, true, 2), (101, false, 12)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse0)
    (cert := [(0, true, 13), (1, true, 19), (2, true, 108), (3, true, 20), (4, true, 26), (6, true, 20), (7, true, 20), (8, true, 6), (9, true, 4), (10, true, 4), (11, true, 78), (13, true, 1), (14, true, 6), (15, true, 6), (16, true, 10), (17, true, 6), (19, true, 30), (21, true, 26), (22, true, 20), (23, true, 10), (24, true, 10), (25, true, 6), (26, true, 20), (27, true, 12), (28, true, 22), (29, true, 6), (31, true, 29), (34, true, 1), (35, true, 6), (36, true, 4), (39, true, 1), (40, true, 6), (41, true, 6), (42, true, 10), (43, true, 6), (46, true, 1), (47, true, 1), (51, true, 1), (55, true, 21), (56, true, 1), (59, true, 7), (62, true, 6), (64, true, 11), (67, true, 7), (70, true, 1), (71, true, 9), (72, true, 42), (73, true, 36), (74, true, 31), (75, true, 104), (76, true, 36), (77, true, 20), (78, true, 6), (79, true, 6), (80, true, 4), (81, true, 4), (82, true, 6), (83, true, 10), (84, true, 6), (85, true, 4), (86, true, 6), (87, true, 6), (88, true, 10), (89, true, 6), (90, true, 6), (91, true, 6), (92, true, 10), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 4), (97, true, 6), (98, false, 84), (99, true, 30), (100, true, 26), (101, true, 29)])
    (bcert := [(238, false, 14), (1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1190, false, 6), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1268, false, 6), (1270, false, 2), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 6), (1316, false, 6), (1317, false, 6), (1348, false, 6), (1349, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

