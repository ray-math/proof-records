import ProofLab.Erdos1011SparseS8L5KeyR125J101T2R125J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 4), (1, true, 10), (2, true, 2), (3, true, 6), (4, true, 20), (5, true, 2), (6, true, 2), (8, true, 2), (9, true, 2), (13, true, 12), (15, true, 2), (23, true, 22), (25, true, 2), (27, true, 4), (28, true, 2), (29, true, 2), (31, true, 2), (32, true, 2), (36, true, 2), (38, true, 2), (39, true, 2), (43, true, 4), (44, true, 2), (46, true, 2), (49, true, 2), (51, true, 4), (55, true, 2), (61, true, 2), (63, true, 6), (66, true, 2), (71, true, 1), (72, true, 8), (73, true, 10), (74, true, 4), (75, true, 16), (76, true, 10), (77, true, 2), (78, true, 10), (81, true, 4), (84, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (93, true, 2), (95, true, 6), (97, false, 12), (98, false, 22)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1166, false, 4), (1190, false, 6), (1198, false, 4), (1222, false, 6), (1230, false, 4), (1252, false, 6), (1253, false, 6), (1254, false, 2), (1256, false, 6), (1260, false, 6), (1261, false, 4), (1262, false, 2), (1268, false, 6), (1270, false, 2), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 2), (1292, false, 4), (1293, false, 4), (1316, false, 6), (1317, false, 6), (1318, false, 2), (1324, false, 4), (1325, false, 4), (1348, false, 6), (1349, false, 6), (1350, false, 2), (1356, false, 4), (1357, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 20), (3, true, 15), (4, true, 127), (5, true, 12), (6, true, 42), (8, true, 18), (9, true, 18), (10, true, 2), (13, true, 96), (16, true, 2), (17, true, 32), (21, true, 2), (24, true, 10), (25, true, 18), (26, true, 13), (27, true, 15), (28, true, 18), (30, true, 28), (33, true, 2), (35, true, 7), (36, true, 10), (38, true, 10), (40, true, 2), (42, true, 7), (43, true, 22), (45, true, 2), (46, true, 3), (49, true, 2), (52, true, 6), (53, true, 6), (54, true, 8), (56, true, 2), (58, true, 19), (63, true, 32), (66, true, 10), (69, true, 3), (70, true, 2), (72, true, 39), (73, true, 41), (74, true, 16), (75, true, 116), (76, true, 71), (77, true, 10), (78, true, 45), (80, true, 7), (81, true, 20), (83, true, 7), (84, true, 22), (85, true, 1), (87, true, 9), (88, true, 22), (89, true, 22), (90, true, 22), (92, true, 2), (93, true, 8), (95, true, 21), (97, false, 96), (98, true, 10), (99, false, 34)])
    (bcert := [(108, false, 8), (116, false, 8), (1126, false, 23), (1134, false, 23), (1142, false, 23), (1158, false, 23), (1166, false, 15), (1174, false, 2), (1190, false, 23), (1198, false, 15), (1222, false, 21), (1230, false, 13), (1252, false, 23), (1253, false, 23), (1254, false, 1), (1256, false, 23), (1257, false, 2), (1260, false, 23), (1261, false, 15), (1262, false, 1), (1268, false, 23), (1270, false, 1), (1272, false, 21), (1284, false, 23), (1285, false, 21), (1286, false, 1), (1292, false, 15), (1293, false, 13), (1300, false, 2), (1316, false, 23), (1317, false, 23), (1318, false, 1), (1320, false, 2), (1321, false, 2), (1324, false, 15), (1325, false, 15), (1348, false, 21), (1349, false, 21), (1356, false, 13), (1357, false, 13)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 22), (3, true, 18), (4, true, 115), (8, true, 22), (9, true, 22), (11, true, 9), (13, true, 75), (16, true, 2), (18, true, 21), (19, true, 21), (22, true, 9), (24, true, 12), (25, true, 22), (26, true, 16), (27, true, 18), (28, true, 22), (30, true, 34), (33, true, 2), (36, true, 12), (37, true, 3), (38, true, 12), (40, true, 2), (43, true, 27), (45, true, 2), (48, true, 2), (49, true, 2), (52, true, 8), (53, true, 6), (54, true, 12), (57, true, 12), (63, true, 39), (66, true, 12), (69, true, 4), (70, true, 2), (72, true, 41), (73, true, 41), (74, true, 11), (75, true, 88), (76, true, 50), (77, true, 12), (78, true, 64), (81, true, 27), (84, true, 27), (88, true, 27), (89, true, 36), (90, true, 27), (93, true, 1), (94, true, 9), (95, true, 28), (97, false, 84), (98, true, 12), (99, true, 42)])
    (bcert := [(108, false, 10), (116, false, 10), (1126, false, 28), (1134, false, 28), (1142, false, 28), (1158, false, 28), (1166, false, 27), (1190, false, 28), (1198, false, 27), (1222, false, 28), (1230, false, 27), (1252, false, 37), (1253, false, 37), (1254, false, 1), (1256, false, 37), (1257, false, 9), (1260, false, 37), (1261, false, 27), (1262, false, 1), (1268, false, 37), (1270, false, 1), (1272, false, 37), (1284, false, 37), (1285, false, 28), (1286, false, 1), (1292, false, 36), (1293, false, 27), (1300, false, 9), (1316, false, 37), (1317, false, 28), (1318, false, 1), (1324, false, 36), (1325, false, 27), (1332, false, 9), (1348, false, 37), (1349, false, 28), (1350, false, 1), (1356, false, 36), (1357, false, 27), (1364, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R125J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 125 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R125J101t2_sparse0)
    (cert := [(0, true, 86), (1, true, 104), (3, true, 48), (4, true, 76), (5, true, 30), (7, true, 8), (8, true, 38), (9, true, 38), (10, true, 10), (12, true, 10), (14, true, 40), (15, true, 38), (20, true, 10), (23, true, 332), (25, true, 38), (26, true, 28), (27, true, 48), (28, true, 38), (29, true, 38), (31, true, 38), (32, true, 38), (34, true, 10), (39, true, 38), (41, true, 10), (44, true, 38), (46, true, 30), (47, true, 8), (49, true, 30), (50, true, 8), (51, true, 76), (55, true, 48), (59, true, 30), (60, true, 8), (62, true, 30), (64, true, 8), (65, true, 10), (67, true, 6), (68, true, 22), (71, true, 19), (72, true, 84), (73, true, 122), (74, true, 96), (75, true, 96), (76, true, 132), (77, true, 30), (78, true, 46), (79, true, 10), (82, true, 10), (86, true, 10), (91, true, 10), (93, true, 46), (95, true, 36), (96, true, 10), (97, true, 40), (98, false, 332)])
    (bcert := [(1126, false, 46), (1134, false, 46), (1142, false, 46), (1158, false, 46), (1190, false, 46), (1222, false, 46), (1252, false, 46), (1253, false, 46), (1254, false, 46), (1256, false, 46), (1260, false, 46), (1262, false, 46), (1268, false, 46), (1270, false, 46), (1272, false, 36), (1284, false, 46), (1285, false, 36), (1286, false, 46), (1288, false, 10), (1316, false, 46), (1317, false, 36), (1318, false, 46), (1320, false, 10), (1348, false, 46), (1349, false, 36), (1350, false, 46), (1352, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R125J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

