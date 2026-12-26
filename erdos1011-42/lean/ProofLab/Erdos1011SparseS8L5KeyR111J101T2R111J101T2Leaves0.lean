import ProofLab.Erdos1011SparseS8L5KeyR111J101T2R111J101T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 12), (2, true, 3), (3, true, 6), (4, true, 2), (5, true, 37), (6, true, 6), (7, true, 6), (9, true, 6), (11, true, 2), (15, true, 2), (18, true, 31), (21, true, 3), (24, true, 2), (31, true, 3), (32, true, 6), (33, true, 6), (34, true, 4), (35, true, 2), (41, true, 12), (43, true, 3), (46, true, 4), (51, true, 3), (53, true, 3), (56, true, 4), (59, true, 3), (62, true, 3), (63, true, 3), (64, true, 3), (65, true, 3), (67, true, 3), (68, true, 3), (70, true, 3), (74, true, 7), (79, true, 9), (81, true, 3), (83, true, 12), (84, true, 12), (85, true, 12), (86, true, 40), (87, true, 12), (88, true, 3), (90, true, 10), (91, true, 4), (92, true, 4), (93, true, 4), (94, true, 6), (95, true, 4), (96, true, 4), (97, true, 2), (99, false, 31)])
    (bcert := [(1140, false, 4), (1142, false, 4), (1144, false, 4), (1172, false, 4), (1176, false, 4), (1204, false, 4), (1208, false, 4), (1236, false, 4), (1240, false, 4), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1284, false, 6), (1285, false, 6), (1286, false, 2), (1288, false, 6), (1289, false, 6), (1316, false, 6), (1317, false, 6), (1318, false, 2), (1320, false, 6), (1321, false, 6), (1348, false, 6), (1349, false, 6), (1350, false, 2), (1352, false, 6), (1353, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 1), (1, true, 3), (5, true, 3), (6, true, 3), (7, true, 3), (8, true, 9), (9, true, 3), (13, true, 1), (17, true, 1), (29, true, 1), (32, true, 4), (33, true, 4), (34, true, 4), (37, true, 40), (41, true, 24), (42, true, 1), (45, true, 1), (46, true, 1), (50, true, 1), (54, true, 1), (55, true, 1), (60, true, 1), (64, true, 3), (65, true, 3), (66, true, 3), (67, true, 3), (71, true, 1), (72, true, 1), (80, true, 13), (82, true, 6), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 4), (87, true, 4), (88, true, 3), (89, true, 1), (100, false, 40)])
    (bcert := [(118, false, 9), (230, false, 8), (236, false, 8), (238, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 18), (1, true, 4), (3, true, 16), (5, true, 6), (6, true, 6), (9, true, 6), (11, true, 4), (16, true, 4), (19, true, 46), (20, true, 2), (23, true, 2), (26, true, 2), (27, true, 40), (30, true, 2), (32, true, 6), (33, true, 6), (34, true, 2), (35, true, 4), (38, true, 14), (39, true, 4), (41, true, 8), (44, true, 2), (47, true, 12), (49, true, 2), (52, true, 2), (55, true, 6), (57, true, 6), (58, true, 2), (61, true, 2), (63, true, 2), (64, true, 4), (66, true, 4), (68, true, 2), (69, true, 2), (73, true, 14), (78, true, 8), (81, true, 2), (82, true, 1), (83, true, 22), (84, true, 22), (85, true, 20), (86, true, 22), (87, true, 62), (88, true, 6), (90, true, 28), (91, true, 12), (92, true, 12), (93, true, 12), (94, true, 16), (95, true, 12), (96, true, 12), (97, true, 4), (99, true, 46), (100, true, 14), (102, false, 40)])
    (bcert := [(1140, false, 12), (1142, false, 12), (1144, false, 12), (1172, false, 12), (1176, false, 12), (1204, false, 12), (1208, false, 12), (1236, false, 12), (1240, false, 12), (1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1257, false, 16), (1260, false, 16), (1262, false, 16), (1284, false, 16), (1285, false, 16), (1286, false, 4), (1288, false, 16), (1289, false, 16), (1316, false, 16), (1317, false, 16), (1318, false, 4), (1320, false, 16), (1321, false, 16), (1348, false, 16), (1349, false, 16), (1350, false, 4), (1352, false, 16), (1353, false, 16)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J101t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 101 2 ++ [⟨[(184, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(198, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J101t2_sparse0)
    (cert := [(0, true, 18), (3, true, 13), (5, true, 8), (9, true, 6), (10, true, 2), (11, true, 3), (12, true, 4), (14, true, 2), (15, true, 6), (16, true, 1), (19, true, 8), (22, true, 2), (25, true, 2), (26, true, 5), (28, true, 8), (32, true, 6), (33, true, 6), (35, true, 4), (36, true, 2), (38, true, 18), (39, true, 7), (40, true, 5), (48, true, 5), (57, true, 5), (64, true, 6), (72, true, 3), (75, true, 1), (76, true, 1), (77, true, 6), (82, true, 3), (83, true, 18), (84, true, 18), (85, true, 20), (86, true, 20), (87, true, 20), (88, true, 6), (90, true, 19), (91, true, 5), (92, true, 5), (93, true, 5), (94, true, 14), (95, true, 5), (96, true, 5), (97, true, 7), (98, true, 2), (99, true, 8), (100, true, 18), (102, true, 8)])
    (bcert := [(1140, false, 5), (1142, false, 5), (1144, false, 5), (1172, false, 5), (1176, false, 5), (1204, false, 5), (1208, false, 5), (1236, false, 5), (1240, false, 5), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 12), (1260, false, 14), (1261, false, 2), (1262, false, 14), (1284, false, 14), (1285, false, 12), (1286, false, 9), (1288, false, 14), (1289, false, 12), (1292, false, 2), (1294, false, 2), (1316, false, 14), (1317, false, 12), (1318, false, 9), (1320, false, 14), (1321, false, 12), (1324, false, 2), (1326, false, 2), (1348, false, 14), (1349, false, 12), (1350, false, 9), (1352, false, 14), (1353, false, 12), (1356, false, 2), (1358, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J101t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

