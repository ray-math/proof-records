import ProofLab.Erdos1011N41S8L5R61J37T2Sparse8

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf16 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse8)
    (cert := [(0, true, 27), (1, true, 7), (3, true, 30), (5, true, 10), (7, true, 28), (8, true, 18), (9, true, 10), (10, true, 7), (12, true, 18), (13, true, 18), (15, true, 6), (16, true, 9), (18, true, 118), (19, true, 18), (20, true, 18), (21, true, 18), (22, true, 100), (23, true, 82), (26, true, 6), (27, true, 9), (28, true, 37), (29, true, 19), (30, true, 19), (32, true, 6), (33, true, 18), (34, true, 36), (35, true, 18), (36, true, 37), (38, true, 6), (39, true, 7), (40, true, 6), (41, true, 6), (42, true, 6), (43, true, 12), (44, true, 1), (45, true, 1), (46, true, 10), (47, true, 3), (48, true, 6), (49, true, 27), (50, true, 37), (51, true, 18), (52, true, 11), (53, true, 7), (54, true, 9), (55, true, 9), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 10), (61, true, 9), (62, true, 1), (63, true, 1), (64, true, 9), (65, true, 1), (66, true, 9), (67, true, 118), (68, true, 18), (69, true, 18), (71, true, 37), (72, true, 38), (73, true, 100), (74, false, 100)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1188, false, 10), (1189, false, 10), (1190, false, 1), (1192, false, 10), (1193, false, 1), (1196, false, 10), (1197, false, 10), (1198, false, 1), (1204, false, 10), (1208, false, 1), (1220, false, 10), (1221, false, 1), (1224, false, 10), (1225, false, 1), (1228, false, 9), (1236, false, 1), (1240, false, 1), (1252, false, 10), (1253, false, 10), (1254, false, 1), (1256, false, 10), (1257, false, 1), (1260, false, 10), (1261, false, 10), (1262, false, 1), (1268, false, 10), (1272, false, 1), (1284, false, 10), (1285, false, 1), (1288, false, 10), (1289, false, 1), (1292, false, 9), (1300, false, 1), (1304, false, 1), (1316, false, 9), (1317, false, 9), (1320, false, 9), (1324, false, 9), (1325, false, 9), (1332, false, 9), (1348, false, 9), (1352, false, 9), (1356, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf17 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse8)
    (cert := [(0, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 2), (7, true, 2), (8, true, 2), (11, true, 2), (14, true, 2), (17, true, 2), (18, true, 16), (19, true, 2), (21, true, 2), (24, true, 2), (25, true, 2), (28, true, 16), (29, true, 2), (31, true, 14), (33, true, 2), (34, true, 4), (35, true, 2), (37, true, 4), (43, true, 2), (48, true, 1), (49, true, 2), (50, true, 2), (67, true, 16), (68, true, 2), (70, true, 2), (71, true, 16), (72, true, 2), (74, true, 2), (75, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse8_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
