import ProofLab.Erdos1011SparseS8L5KeyR125J101T3R125J101T3Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 5), (4, true, 1), (6, true, 5), (14, true, 5), (15, true, 5), (16, true, 1), (24, true, 26), (28, true, 5), (30, true, 5), (31, true, 5), (33, true, 5), (37, true, 6), (47, true, 6), (54, true, 6), (57, true, 5), (58, true, 1), (59, true, 5), (60, true, 1), (62, true, 12), (68, true, 5), (69, true, 1), (73, true, 5), (74, true, 1), (76, true, 5), (78, true, 1), (80, true, 2), (81, true, 4), (82, true, 3), (86, true, 5), (87, true, 4), (88, true, 5), (89, true, 5), (90, true, 5), (119, true, 5), (120, false, 26)])
    (bcert := [(110, false, 6), (118, false, 1), (236, false, 1), (238, false, 2), (244, false, 1), (246, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (5, true, 2), (6, true, 2), (14, true, 2), (16, true, 2), (25, true, 2), (26, true, 8), (28, true, 2), (33, true, 2), (35, true, 2), (38, true, 2), (48, true, 2), (55, true, 2), (57, true, 2), (59, true, 2), (63, true, 4), (68, true, 2), (73, true, 2), (76, true, 2), (80, true, 2), (82, true, 1), (85, true, 2), (86, true, 2), (88, true, 2), (89, true, 2), (90, true, 2), (119, true, 2), (120, true, 2), (122, false, 8)])
    (bcert := [(238, false, 4), (246, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 545), (1, true, 282), (2, true, 493), (3, true, 347), (5, true, 310), (6, true, 310), (8, true, 183), (9, true, 37), (10, true, 62), (11, true, 37), (13, true, 121), (14, true, 1772), (16, true, 62), (17, true, 62), (18, true, 62), (19, true, 99), (20, true, 1400), (22, true, 220), (23, true, 37), (25, true, 310), (27, true, 352), (28, true, 310), (31, true, 380), (32, true, 240), (33, true, 310), (34, true, 136), (35, true, 306), (36, true, 178), (39, true, 62), (42, true, 42), (44, true, 62), (45, true, 183), (46, true, 99), (49, true, 62), (51, true, 62), (52, true, 79), (53, true, 121), (55, true, 62), (56, true, 73), (57, true, 31), (61, true, 62), (64, true, 248), (65, true, 124), (67, true, 62), (68, true, 124), (71, true, 195), (73, true, 8), (75, true, 99), (77, true, 282), (79, true, 161), (83, true, 62), (84, true, 93), (85, true, 691), (86, true, 666), (87, true, 446), (88, true, 607), (89, true, 2029), (90, true, 310), (92, true, 178), (93, true, 183), (94, true, 37), (95, true, 121), (96, true, 99), (97, true, 220), (98, true, 42), (99, true, 62), (100, true, 183), (101, true, 99), (102, true, 62), (103, true, 79), (104, true, 121), (105, true, 42), (106, true, 62), (107, true, 62), (108, true, 141), (109, true, 99), (110, true, 220), (111, true, 99), (112, true, 79), (113, true, 99), (114, true, 99), (115, true, 37), (116, true, 79), (117, true, 42), (118, true, 62), (119, true, 1772), (120, true, 310), (121, false, 1437), (122, true, 352)])
    (bcert := [(1126, false, 99), (1134, false, 99), (1142, false, 99), (1158, false, 99), (1190, false, 99), (1252, false, 178), (1253, false, 178), (1254, false, 99), (1256, false, 178), (1257, false, 37), (1260, false, 178), (1262, false, 99), (1268, false, 178), (1270, false, 99), (1272, false, 79), (1284, false, 178), (1285, false, 141), (1286, false, 57), (1292, false, 37), (1316, false, 178), (1317, false, 116), (1318, false, 57), (1320, false, 99), (1321, false, 37), (1348, false, 79), (1349, false, 79)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t3_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 3 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t3_sparse1)
    (cert := [(0, true, 28), (2, true, 26), (5, true, 26), (6, true, 26), (7, true, 2), (12, true, 2), (14, true, 26), (16, true, 26), (19, true, 2), (21, true, 26), (25, true, 26), (26, true, 104), (28, true, 26), (29, true, 2), (33, true, 26), (34, true, 2), (35, true, 28), (36, true, 2), (38, true, 26), (40, true, 2), (41, true, 2), (43, true, 2), (48, true, 26), (50, true, 2), (51, true, 2), (52, true, 2), (55, true, 26), (57, true, 26), (59, true, 26), (63, true, 52), (66, true, 2), (68, true, 22), (70, true, 6), (72, true, 10), (73, true, 18), (76, true, 26), (80, true, 26), (82, true, 13), (85, true, 28), (86, true, 28), (87, true, 2), (88, true, 28), (89, true, 28), (90, true, 26), (91, true, 2), (119, true, 26), (120, true, 26), (121, true, 26), (122, false, 104)])
    (bcert := [(238, false, 52), (246, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t3_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

