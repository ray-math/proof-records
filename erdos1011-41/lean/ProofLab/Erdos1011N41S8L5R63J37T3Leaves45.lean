import ProofLab.Erdos1011N41S8L5R63J37T3Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse45)
    (cert := [(0, true, 1), (1, true, 1), (2, true, 2), (4, true, 1), (8, true, 2), (11, true, 1), (15, true, 1), (16, true, 2), (17, true, 5), (19, true, 6), (20, true, 5), (22, true, 1), (25, true, 1), (26, true, 2), (27, true, 1), (32, true, 1), (40, true, 1), (43, true, 2), (44, true, 1), (46, true, 1), (47, true, 1), (50, true, 1), (52, true, 1), (57, true, 1), (61, true, 1), (65, true, 1), (67, true, 2), (68, false, 1), (69, true, 2), (73, true, 1), (74, false, 2), (75, true, 6), (76, true, 1), (77, true, 5), (78, false, 5)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1324, false, 1), (1326, false, 1), (1348, false, 1), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse45)
    (cert := [(0, true, 31), (1, true, 7), (2, true, 26), (3, true, 11), (4, true, 23), (5, true, 19), (6, true, 2), (7, true, 9), (9, true, 6), (10, true, 1), (11, true, 26), (12, true, 1), (13, true, 18), (14, true, 3), (16, true, 109), (17, true, 22), (18, true, 11), (19, true, 24), (21, true, 28), (22, true, 32), (23, true, 18), (24, true, 3), (26, true, 101), (27, true, 79), (28, true, 18), (29, true, 18), (30, true, 18), (31, true, 6), (32, true, 28), (33, true, 18), (34, true, 6), (35, true, 12), (36, true, 36), (37, true, 3), (38, true, 6), (39, true, 3), (41, true, 1), (42, true, 9), (43, true, 33), (44, true, 32), (45, true, 18), (46, true, 9), (47, true, 26), (48, true, 1), (49, true, 3), (51, true, 3), (53, true, 6), (54, true, 3), (55, true, 6), (56, true, 3), (58, true, 1), (59, true, 3), (60, true, 3), (62, true, 6), (63, true, 3), (64, true, 1), (65, true, 3), (66, true, 2), (67, true, 101), (68, false, 79), (69, true, 109), (70, true, 11), (73, true, 32), (74, false, 35), (75, true, 24), (76, true, 10), (77, true, 22), (78, true, 28)])
    (bcert := [(1188, false, 9), (1189, false, 9), (1190, false, 9), (1192, false, 9), (1193, false, 4), (1198, false, 9), (1204, false, 9), (1206, false, 9), (1208, false, 6), (1220, false, 9), (1221, false, 6), (1222, false, 9), (1224, false, 5), (1225, false, 3), (1236, false, 3), (1238, false, 3), (1240, false, 2), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 5), (1286, false, 6), (1288, false, 5), (1289, false, 5), (1292, false, 3), (1300, false, 6), (1304, false, 5), (1316, false, 6), (1317, false, 4), (1318, false, 6), (1320, false, 3), (1321, false, 1), (1348, false, 6), (1349, false, 3), (1350, false, 6), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
