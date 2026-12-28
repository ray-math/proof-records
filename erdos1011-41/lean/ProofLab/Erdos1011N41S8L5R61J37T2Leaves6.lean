import ProofLab.Erdos1011N41S8L5R61J37T2Sparse6

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf12 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse6)
    (cert := [(0, true, 14), (2, true, 16), (3, true, 12), (4, true, 4), (6, true, 4), (8, true, 4), (11, true, 4), (12, true, 4), (14, true, 18), (16, true, 22), (17, true, 4), (18, true, 12), (20, true, 4), (21, true, 10), (22, true, 4), (24, true, 4), (28, true, 22), (29, true, 22), (30, true, 4), (33, true, 4), (35, true, 8), (37, true, 4), (39, true, 6), (40, true, 2), (42, true, 4), (46, true, 4), (48, true, 4), (50, true, 8), (52, true, 2), (53, true, 1), (54, true, 4), (55, true, 3), (56, true, 4), (57, true, 2), (58, true, 18), (59, true, 18), (60, true, 4), (61, true, 22), (62, true, 2), (63, true, 5), (64, true, 7), (65, true, 7), (66, true, 7), (67, true, 7), (68, true, 4), (69, true, 6), (70, true, 4), (71, true, 4), (72, true, 22), (73, true, 4), (74, true, 12), (75, false, 18), (76, true, 10), (77, true, 22), (78, true, 22)])
    (bcert := [(1126, false, 15), (1134, false, 15), (1142, false, 15), (1158, false, 15), (1166, false, 9), (1174, false, 7), (1188, false, 15), (1189, false, 15), (1190, false, 8), (1192, false, 15), (1193, false, 7), (1196, false, 15), (1197, false, 9), (1198, false, 8), (1204, false, 15), (1206, false, 8), (1208, false, 11), (1220, false, 15), (1221, false, 11), (1222, false, 8), (1224, false, 11), (1225, false, 7), (1228, false, 9), (1229, false, 5), (1230, false, 2), (1236, false, 7), (1240, false, 7), (1252, false, 15), (1253, false, 15), (1254, false, 8), (1256, false, 15), (1257, false, 7), (1260, false, 15), (1261, false, 9), (1262, false, 8), (1268, false, 15), (1270, false, 8), (1272, false, 11), (1284, false, 15), (1285, false, 11), (1286, false, 8), (1288, false, 11), (1289, false, 7), (1292, false, 9), (1293, false, 5), (1294, false, 2), (1300, false, 7), (1304, false, 7), (1316, false, 8), (1317, false, 8), (1318, false, 1), (1320, false, 8), (1324, false, 8), (1325, false, 2), (1326, false, 1), (1332, false, 8), (1334, false, 1), (1336, false, 4), (1348, false, 8), (1349, false, 4), (1350, false, 1), (1352, false, 4), (1356, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf13 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse6)
    (cert := [(0, true, 6), (1, true, 6), (3, true, 6), (4, true, 6), (5, true, 4), (7, true, 4), (8, true, 6), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 6), (13, true, 4), (15, true, 6), (16, true, 2), (17, true, 2), (19, true, 4), (20, true, 6), (22, true, 4), (23, true, 6), (25, true, 4), (26, true, 6), (27, true, 100), (31, true, 6), (32, true, 4), (34, true, 10), (36, true, 20), (38, true, 10), (41, true, 20), (43, true, 2), (44, true, 8), (45, true, 6), (47, true, 4), (49, true, 10), (51, true, 20), (57, true, 5), (58, true, 6), (59, true, 6), (60, true, 6), (72, true, 2), (73, true, 2), (75, true, 6), (76, false, 100)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse6_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
