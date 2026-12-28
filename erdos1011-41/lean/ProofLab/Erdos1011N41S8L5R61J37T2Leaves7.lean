import ProofLab.Erdos1011N41S8L5R61J37T2Sparse7

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf14 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse7)
    (cert := [(0, true, 6), (2, true, 12), (3, true, 2), (4, true, 12), (5, true, 10), (6, true, 4), (8, true, 2), (10, true, 2), (12, true, 2), (13, true, 4), (15, true, 34), (16, true, 12), (17, true, 4), (18, true, 10), (19, true, 2), (21, true, 2), (22, true, 4), (26, true, 42), (27, true, 30), (29, true, 4), (31, true, 2), (33, true, 6), (34, true, 2), (36, true, 4), (37, true, 2), (39, true, 4), (41, true, 4), (42, true, 4), (44, true, 8), (47, true, 2), (49, true, 4), (51, true, 1), (52, true, 1), (53, true, 10), (54, true, 8), (55, true, 4), (56, true, 18), (63, true, 6), (65, true, 6), (66, true, 6), (67, true, 6), (68, true, 2), (70, true, 4), (71, true, 2), (72, true, 12), (73, true, 4), (74, true, 10), (75, true, 34), (76, true, 42), (77, false, 30)])
    (bcert := [(1126, false, 12), (1134, false, 12), (1142, false, 12), (1158, false, 12), (1166, false, 12), (1174, false, 6), (1188, false, 12), (1189, false, 12), (1190, false, 6), (1192, false, 12), (1193, false, 6), (1196, false, 12), (1197, false, 12), (1198, false, 6), (1204, false, 12), (1206, false, 6), (1208, false, 10), (1220, false, 12), (1221, false, 10), (1222, false, 6), (1224, false, 8), (1225, false, 6), (1228, false, 12), (1229, false, 10), (1230, false, 6), (1236, false, 6), (1240, false, 6), (1252, false, 12), (1253, false, 12), (1254, false, 6), (1256, false, 12), (1257, false, 6), (1260, false, 12), (1261, false, 12), (1262, false, 6), (1268, false, 12), (1270, false, 6), (1272, false, 10), (1284, false, 12), (1285, false, 10), (1286, false, 6), (1288, false, 8), (1289, false, 6), (1292, false, 12), (1293, false, 10), (1294, false, 6), (1300, false, 6), (1304, false, 6), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1332, false, 6), (1336, false, 4), (1348, false, 6), (1349, false, 4), (1352, false, 2), (1356, false, 6), (1357, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf15 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse7)
    (cert := [(0, true, 5), (1, true, 2), (4, true, 11), (5, true, 10), (6, true, 2), (7, true, 2), (9, true, 1), (10, true, 1), (11, true, 2), (14, true, 2), (15, true, 2), (16, true, 13), (17, true, 2), (18, true, 11), (19, true, 2), (20, true, 51), (21, true, 2), (22, true, 2), (23, true, 3), (24, true, 11), (25, true, 3), (26, true, 5), (28, true, 10), (30, true, 2), (31, true, 2), (32, true, 4), (35, true, 2), (37, true, 12), (38, true, 3), (40, true, 2), (41, true, 2), (43, true, 2), (45, true, 4), (46, true, 3), (48, true, 11), (50, true, 3), (51, true, 1), (53, true, 13), (54, true, 5), (55, true, 2), (56, true, 19), (57, true, 3), (58, true, 11), (59, true, 3), (60, true, 8), (61, true, 3), (62, true, 3), (63, true, 11), (64, true, 3), (65, true, 8), (67, true, 11), (68, true, 3), (69, true, 8), (72, true, 13), (73, true, 2), (74, true, 11), (75, true, 2), (76, true, 5), (77, true, 10), (78, false, 51)])
    (bcert := [(1126, false, 11), (1134, false, 11), (1142, false, 11), (1158, false, 11), (1166, false, 11), (1188, false, 19), (1189, false, 19), (1190, false, 11), (1192, false, 19), (1193, false, 19), (1196, false, 19), (1197, false, 19), (1198, false, 11), (1204, false, 19), (1206, false, 3), (1208, false, 16), (1220, false, 19), (1221, false, 19), (1222, false, 11), (1224, false, 19), (1225, false, 19), (1228, false, 19), (1229, false, 19), (1230, false, 11), (1236, false, 16), (1240, false, 16), (1252, false, 8), (1253, false, 8), (1256, false, 8), (1260, false, 8), (1261, false, 8), (1268, false, 8), (1272, false, 5), (1284, false, 8), (1285, false, 8), (1292, false, 8), (1293, false, 8), (1316, false, 8), (1317, false, 8), (1324, false, 8), (1325, false, 8), (1348, false, 8), (1349, false, 8), (1356, false, 8), (1357, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse7_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
