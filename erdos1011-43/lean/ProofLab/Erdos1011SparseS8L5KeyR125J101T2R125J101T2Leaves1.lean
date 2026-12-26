import ProofLab.Erdos1011SparseS8L5KeyR125J101T2R125J101T2Sparse1

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 12), (1, true, 6), (2, true, 6), (3, true, 12), (4, true, 6), (5, true, 6), (6, true, 6), (7, true, 6), (11, true, 6), (12, true, 6), (17, true, 6), (18, true, 42), (20, true, 6), (21, true, 12), (23, true, 6), (24, true, 6), (26, true, 6), (29, true, 6), (31, true, 1), (36, true, 1), (37, true, 6), (39, true, 1), (40, true, 1), (42, true, 6), (44, true, 1), (45, true, 5), (46, true, 6), (49, true, 12), (52, true, 6), (56, true, 2), (58, true, 5), (59, true, 5), (60, true, 2), (63, true, 6), (70, true, 3), (72, true, 18), (73, true, 18), (74, true, 6), (75, true, 12), (76, true, 18), (77, true, 6), (78, true, 7), (79, true, 1), (80, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (91, true, 6), (93, true, 6), (95, true, 6), (96, true, 6), (97, false, 42)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1190, false, 6), (1222, false, 6), (1252, false, 6), (1253, false, 6), (1254, false, 5), (1256, false, 6), (1260, false, 6), (1262, false, 5), (1268, false, 6), (1270, false, 5), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 5), (1316, false, 6), (1317, false, 6), (1318, false, 5), (1348, false, 6), (1349, false, 6), (1350, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 316), (1, true, 156), (3, true, 426), (5, true, 150), (6, true, 270), (7, true, 270), (11, true, 750), (12, true, 30), (14, true, 600), (17, true, 150), (19, true, 150), (20, true, 270), (21, true, 264), (22, true, 156), (23, true, 270), (24, true, 46), (25, true, 328), (26, true, 46), (30, true, 30), (31, true, 40), (35, true, 150), (38, true, 30), (39, true, 40), (40, true, 150), (42, true, 30), (43, true, 30), (48, true, 30), (50, true, 120), (51, true, 60), (52, true, 150), (55, true, 80), (58, true, 110), (61, true, 300), (64, true, 150), (67, true, 45), (68, true, 30), (72, true, 592), (73, true, 592), (74, true, 286), (75, true, 316), (76, true, 1192), (77, true, 150), (78, true, 426), (79, true, 40), (80, true, 150), (81, true, 40), (82, true, 150), (83, true, 40), (84, true, 150), (85, true, 150), (86, true, 150), (91, true, 166), (93, true, 276), (95, true, 750), (96, true, 150), (97, true, 150), (98, false, 600)])
    (bcert := [(108, false, 120), (116, false, 120), (1126, false, 276), (1134, false, 276), (1142, false, 276), (1158, false, 276), (1166, false, 110), (1190, false, 276), (1198, false, 110), (1222, false, 276), (1230, false, 110), (1252, false, 276), (1253, false, 276), (1254, false, 126), (1256, false, 276), (1260, false, 276), (1261, false, 110), (1262, false, 126), (1268, false, 276), (1270, false, 126), (1272, false, 276), (1284, false, 276), (1285, false, 276), (1286, false, 126), (1292, false, 110), (1293, false, 110), (1316, false, 276), (1317, false, 276), (1318, false, 126), (1324, false, 110), (1325, false, 110), (1348, false, 276), (1349, false, 276), (1350, false, 126), (1356, false, 110), (1357, false, 110)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf6 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 16), (1, true, 6), (3, true, 16), (6, true, 10), (7, true, 10), (12, true, 10), (15, true, 10), (16, true, 10), (17, true, 10), (19, true, 10), (20, true, 10), (21, true, 14), (22, true, 6), (23, true, 10), (24, true, 6), (25, true, 8), (26, true, 6), (27, true, 76), (30, true, 10), (33, true, 6), (34, true, 2), (36, true, 4), (38, true, 10), (39, true, 6), (40, true, 6), (41, true, 10), (43, true, 8), (44, true, 2), (47, true, 10), (50, true, 20), (52, true, 10), (56, true, 2), (57, true, 10), (58, true, 4), (62, true, 16), (65, true, 10), (70, true, 5), (72, true, 22), (73, true, 22), (74, true, 6), (75, true, 16), (76, true, 22), (77, true, 10), (78, true, 12), (79, true, 6), (80, true, 6), (81, true, 6), (82, true, 6), (83, true, 6), (84, true, 6), (85, true, 6), (86, true, 6), (91, true, 6), (93, true, 6), (96, true, 10), (97, true, 10), (98, true, 20), (99, false, 76)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1190, false, 6), (1222, false, 6), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1260, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1316, false, 6), (1317, false, 6), (1348, false, 6), (1349, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf7 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse1)
    (cert := [(0, true, 226), (1, true, 176), (3, true, 190), (6, true, 120), (7, true, 120), (8, true, 8), (9, true, 98), (10, true, 106), (13, true, 106), (15, true, 220), (16, true, 220), (17, true, 118), (19, true, 116), (20, true, 120), (21, true, 62), (22, true, 172), (23, true, 120), (25, true, 234), (28, true, 120), (32, true, 4), (34, true, 74), (39, true, 4), (40, true, 74), (51, true, 114), (53, true, 2), (54, true, 4), (57, true, 10), (59, true, 40), (60, true, 40), (66, true, 6), (69, true, 6), (71, true, 51), (72, true, 196), (73, true, 196), (74, true, 256), (75, true, 256), (76, true, 302), (77, true, 114), (78, true, 184), (79, true, 4), (80, true, 74), (81, true, 4), (82, true, 74), (83, true, 4), (84, true, 74), (85, true, 108), (86, true, 74), (87, true, 68), (88, true, 36), (89, true, 2), (90, true, 2), (91, true, 4), (92, true, 2), (93, true, 6), (94, true, 68), (96, true, 118), (97, true, 116), (98, true, 440), (99, true, 120)])
    (bcert := [(108, false, 6), (116, false, 6), (1126, false, 76), (1134, false, 76), (1142, false, 76), (1158, false, 76), (1166, false, 70), (1190, false, 76), (1198, false, 70), (1222, false, 76), (1230, false, 70), (1252, false, 110), (1253, false, 110), (1254, false, 2), (1256, false, 110), (1257, false, 36), (1260, false, 110), (1261, false, 104), (1268, false, 110), (1272, false, 6), (1284, false, 110), (1285, false, 6), (1286, false, 2), (1288, false, 68), (1292, false, 106), (1300, false, 36), (1316, false, 110), (1317, false, 6), (1318, false, 2), (1320, false, 68), (1324, false, 106), (1332, false, 36), (1348, false, 110), (1349, false, 6), (1350, false, 2), (1352, false, 68), (1356, false, 106), (1364, false, 36)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

