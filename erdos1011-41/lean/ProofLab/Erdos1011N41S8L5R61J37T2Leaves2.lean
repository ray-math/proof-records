import ProofLab.Erdos1011N41S8L5R61J37T2Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (8, true, 2), (10, true, 2), (12, true, 2), (15, true, 2), (16, true, 16), (17, true, 6), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 2), (22, true, 16), (23, true, 14), (26, true, 2), (27, true, 2), (28, true, 4), (30, true, 2), (31, true, 4), (33, true, 2), (34, true, 2), (37, true, 2), (38, true, 4), (45, true, 1), (46, true, 2), (47, true, 2), (61, true, 16), (62, false, 6), (63, true, 2), (65, true, 16), (66, false, 14)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse2)
    (cert := [(0, true, 32), (3, true, 30), (5, true, 22), (6, true, 6), (7, true, 24), (8, true, 6), (9, true, 4), (11, true, 6), (13, true, 6), (14, true, 6), (17, true, 52), (18, true, 6), (19, true, 24), (20, true, 24), (21, true, 6), (22, true, 48), (24, true, 48), (25, true, 48), (26, true, 6), (27, true, 6), (29, true, 12), (30, true, 6), (32, true, 12), (33, true, 6), (35, true, 6), (36, true, 6), (38, true, 12), (39, true, 2), (40, true, 6), (41, true, 1), (42, true, 4), (43, true, 5), (44, true, 4), (45, true, 3), (46, true, 44), (47, true, 28), (48, true, 6), (49, true, 38), (50, true, 2), (51, true, 7), (52, true, 9), (53, true, 4), (54, true, 9), (55, true, 9), (56, true, 9), (57, true, 4), (58, true, 4), (59, true, 18), (60, true, 16), (62, false, 52), (63, true, 24), (64, true, 18), (65, true, 48), (66, true, 96)])
    (bcert := [(1126, false, 29), (1134, false, 29), (1142, false, 29), (1158, false, 29), (1166, false, 11), (1174, false, 9), (1188, false, 29), (1189, false, 29), (1190, false, 20), (1192, false, 29), (1193, false, 13), (1196, false, 29), (1197, false, 11), (1198, false, 20), (1204, false, 29), (1206, false, 20), (1208, false, 21), (1220, false, 29), (1221, false, 25), (1222, false, 20), (1224, false, 9), (1225, false, 9), (1228, false, 11), (1229, false, 7), (1230, false, 2), (1236, false, 9), (1240, false, 5), (1252, false, 29), (1253, false, 29), (1254, false, 20), (1256, false, 29), (1257, false, 13), (1260, false, 29), (1261, false, 11), (1262, false, 20), (1268, false, 29), (1270, false, 20), (1272, false, 21), (1284, false, 29), (1285, false, 25), (1286, false, 20), (1288, false, 9), (1289, false, 9), (1292, false, 11), (1293, false, 7), (1294, false, 2), (1300, false, 9), (1304, false, 5), (1316, false, 20), (1317, false, 20), (1318, false, 11), (1320, false, 20), (1321, false, 4), (1324, false, 20), (1325, false, 2), (1326, false, 11), (1332, false, 20), (1334, false, 11), (1336, false, 12), (1348, false, 20), (1349, false, 16), (1350, false, 11), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
