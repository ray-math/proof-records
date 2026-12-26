import ProofLab.Erdos1011SparseS8L5KeyR111J37T2R111J37T2Sparse0

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t2_leaf0 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t2_sparse0)
    (cert := [(0, true, 7), (2, true, 2), (7, true, 7), (8, true, 2), (9, true, 6), (10, true, 3), (13, true, 2), (14, true, 2), (15, true, 2), (19, true, 2), (20, true, 2), (21, true, 4), (22, true, 25), (25, true, 2), (27, true, 2), (29, true, 2), (30, true, 2), (31, true, 2), (32, true, 2), (36, true, 6), (41, true, 2), (42, true, 2), (47, true, 2), (48, true, 2), (50, true, 2), (54, true, 6), (57, true, 1), (58, true, 1), (59, true, 2), (60, true, 3), (63, true, 2), (65, true, 3), (68, true, 5), (70, true, 5), (71, true, 2), (72, true, 7), (73, true, 7), (74, true, 2), (76, true, 10), (77, true, 5), (79, true, 3), (81, true, 3), (82, true, 5), (83, true, 3), (84, true, 5), (85, true, 5), (86, true, 3), (87, true, 2), (90, false, 4), (91, false, 25), (93, false, 5)])
    (bcert := [(1140, false, 5), (1142, false, 5), (1144, false, 5), (1172, false, 5), (1176, false, 5), (1204, false, 5), (1206, false, 5), (1208, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 5), (1260, false, 5), (1262, false, 5), (1284, false, 5), (1285, false, 5), (1288, false, 5), (1289, false, 5), (1316, false, 5), (1317, false, 2), (1318, false, 5), (1320, false, 2), (1321, false, 2), (1324, false, 5), (1326, false, 5), (1348, false, 2), (1349, false, 2), (1352, false, 2), (1353, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t2_leaf1 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(278, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t2_sparse0)
    (cert := [(37, true, 1), (44, true, 1), (45, true, 1), (46, true, 1), (92, false, 1), (93, true, 3)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t2_sparse0)
    (cert := [(0, true, 59), (2, true, 12), (3, true, 4), (5, true, 7), (6, true, 5), (7, true, 65), (9, true, 65), (10, true, 58), (11, true, 24), (12, true, 53), (15, true, 29), (16, true, 7), (17, true, 5), (18, true, 7), (19, true, 5), (20, true, 29), (24, true, 7), (26, true, 7), (27, true, 5), (28, true, 12), (30, true, 5), (31, true, 29), (32, true, 29), (33, true, 2), (34, true, 34), (35, true, 12), (36, true, 41), (38, true, 58), (39, true, 17), (40, true, 70), (41, true, 58), (43, true, 2), (47, true, 46), (48, true, 12), (50, true, 29), (51, true, 2), (52, true, 2), (53, true, 7), (54, true, 34), (55, true, 24), (56, true, 29), (57, true, 58), (61, true, 2), (62, true, 19), (63, true, 12), (64, true, 7), (70, true, 29), (71, true, 29), (72, true, 63), (73, true, 70), (74, true, 58), (75, true, 2), (76, true, 5), (78, true, 5), (80, true, 5), (84, true, 5), (88, true, 5), (89, true, 5), (92, true, 145)])
    (bcert := [(1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 5), (1260, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 5), (1288, false, 5), (1289, false, 5), (1292, false, 5), (1316, false, 5), (1318, false, 5), (1320, false, 5), (1348, false, 5), (1350, false, 5), (1352, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_s8l5_R111J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 40 13 0 111 37 2 ++ [⟨[(184, (1 : Int))], some (1 : Int), none⟩, ⟨[(196, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_s8l5_R111J37t2_sparse0)
    (cert := [(0, true, 6), (1, true, 3), (4, true, 3), (5, true, 2), (7, true, 6), (9, true, 9), (10, true, 4), (11, true, 2), (12, true, 5), (14, true, 1), (15, true, 3), (20, true, 3), (21, true, 4), (23, true, 5), (31, true, 3), (32, true, 3), (34, true, 2), (35, true, 2), (36, true, 5), (41, true, 5), (42, true, 1), (44, true, 1), (47, true, 3), (49, true, 3), (50, true, 3), (54, true, 6), (55, true, 1), (56, true, 2), (57, true, 6), (60, true, 1), (62, true, 3), (66, true, 1), (67, true, 1), (69, true, 4), (71, true, 3), (72, true, 3), (73, true, 6), (74, true, 2), (76, true, 2), (77, true, 1), (79, true, 1), (81, true, 1), (82, true, 1), (83, true, 1), (84, true, 1), (85, true, 1), (86, true, 1), (90, false, 4), (91, true, 5)])
    (bcert := [(1140, false, 1), (1142, false, 1), (1144, false, 1), (1172, false, 1), (1176, false, 1), (1204, false, 1), (1206, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1316, false, 1), (1318, false, 1), (1324, false, 1), (1326, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_s8l5_R111J37t2_sparse0_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

