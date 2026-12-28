import ProofLab.Erdos1011N41S8L5R63J37T3Sparse44

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse44)
    (cert := [(0, true, 42), (1, true, 29), (2, true, 58), (4, true, 34), (5, true, 16), (6, true, 18), (7, true, 16), (8, true, 18), (9, true, 6), (10, true, 9), (11, true, 56), (12, true, 9), (13, true, 18), (15, true, 138), (17, true, 9), (18, true, 42), (19, true, 9), (21, true, 114), (23, true, 42), (24, true, 18), (26, true, 2), (27, true, 2), (28, true, 12), (30, true, 244), (31, true, 126), (32, true, 20), (33, true, 7), (34, true, 22), (35, true, 2), (36, true, 25), (38, true, 18), (39, true, 84), (43, true, 18), (44, true, 12), (45, true, 22), (47, true, 18), (49, true, 40), (51, true, 13), (53, true, 12), (55, true, 12), (57, true, 21), (58, true, 9), (59, true, 42), (60, true, 58), (61, true, 18), (62, true, 24), (63, true, 47), (67, true, 4), (68, true, 12), (69, true, 4), (72, true, 12), (73, true, 4), (75, true, 4), (77, true, 4), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 12), (83, true, 12), (84, true, 12), (88, true, 4), (89, true, 12), (90, true, 244), (91, false, 126), (92, true, 138), (93, true, 42), (96, true, 42), (97, false, 71), (98, true, 105), (99, false, 111)])
    (bcert := [(1188, false, 24), (1189, false, 24), (1190, false, 24), (1192, false, 24), (1193, false, 8), (1197, false, 24), (1198, false, 24), (1204, false, 24), (1206, false, 24), (1220, false, 24), (1221, false, 8), (1222, false, 24), (1224, false, 24), (1225, false, 8), (1228, false, 24), (1229, false, 8), (1230, false, 24), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1257, false, 8), (1260, false, 12), (1262, false, 12), (1268, false, 12), (1284, false, 12), (1285, false, 8), (1286, false, 12), (1288, false, 12), (1289, false, 8), (1292, false, 12), (1294, false, 12), (1316, false, 12), (1318, false, 12), (1320, false, 12), (1324, false, 12), (1326, false, 12), (1348, false, 12), (1350, false, 12), (1352, false, 12), (1356, false, 12), (1358, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse44_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse44)
    (cert := [(0, true, 75), (1, true, 44), (2, true, 90), (3, true, 12), (4, true, 49), (5, true, 34), (7, true, 12), (8, true, 22), (9, true, 22), (10, true, 17), (11, true, 27), (12, true, 17), (13, true, 34), (14, true, 3), (15, true, 313), (16, true, 201), (18, true, 73), (19, true, 17), (20, true, 11), (21, true, 17), (22, true, 15), (23, true, 42), (25, true, 34), (26, true, 11), (29, true, 29), (30, true, 297), (31, true, 249), (33, true, 51), (34, true, 34), (35, true, 34), (36, true, 17), (37, true, 26), (38, true, 34), (40, true, 46), (41, true, 43), (42, true, 49), (45, true, 34), (46, true, 14), (47, true, 17), (48, true, 17), (49, true, 68), (50, true, 14), (51, true, 43), (52, true, 14), (54, true, 29), (56, true, 17), (58, true, 17), (59, true, 78), (60, true, 87), (61, true, 34), (62, true, 41), (63, true, 10), (64, true, 3), (65, true, 11), (66, true, 15), (67, true, 11), (68, true, 29), (70, true, 26), (71, true, 15), (74, true, 14), (76, true, 14), (77, true, 26), (78, true, 14), (80, true, 29), (82, true, 26), (83, true, 12), (85, true, 15), (86, true, 14), (87, true, 3), (89, true, 12), (90, true, 297), (91, false, 249), (92, true, 313), (93, true, 73), (96, true, 42), (97, false, 51), (99, true, 38), (100, false, 218)])
    (bcert := [(1188, false, 41), (1189, false, 41), (1190, false, 41), (1192, false, 41), (1193, false, 26), (1197, false, 12), (1198, false, 41), (1204, false, 41), (1206, false, 41), (1208, false, 29), (1220, false, 41), (1221, false, 29), (1222, false, 12), (1224, false, 38), (1225, false, 26), (1228, false, 12), (1230, false, 12), (1236, false, 26), (1240, false, 26), (1252, false, 15), (1253, false, 15), (1254, false, 15), (1256, false, 15), (1257, false, 15), (1260, false, 15), (1262, false, 15), (1268, false, 15), (1272, false, 15), (1284, false, 15), (1285, false, 15), (1286, false, 1), (1288, false, 15), (1289, false, 15), (1292, false, 1), (1294, false, 1), (1300, false, 15), (1304, false, 15), (1316, false, 15), (1317, false, 3), (1320, false, 12), (1348, false, 15), (1349, false, 3), (1352, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse44_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
