import ProofLab.Erdos1011N41S8L5R63J37T2Sparse43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse43)
    (cert := [(0, true, 3), (1, true, 5), (2, true, 2), (6, true, 5), (10, true, 2), (13, true, 14), (14, true, 12), (20, true, 2), (24, true, 3), (25, true, 15), (28, true, 3), (29, true, 3), (30, true, 5), (38, true, 1), (40, true, 3), (42, true, 1), (45, true, 5), (46, true, 3), (48, true, 4), (49, true, 2), (51, true, 2), (59, true, 1), (60, true, 3), (61, true, 1), (62, true, 1), (63, true, 1), (64, true, 1), (65, true, 2), (67, true, 2), (69, true, 11), (72, true, 14), (74, true, 18), (75, false, 12)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 1), (1196, false, 3), (1197, false, 1), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 2), (1220, false, 3), (1221, false, 3), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1229, false, 1), (1230, false, 1), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1257, false, 1), (1260, false, 3), (1261, false, 1), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 2), (1284, false, 3), (1285, false, 3), (1286, false, 1), (1288, false, 1), (1289, false, 1), (1292, false, 1), (1293, false, 1), (1294, false, 1), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2), (1336, false, 1), (1348, false, 2), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse43_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse43)
    (cert := [(0, true, 5), (1, true, 9), (2, true, 7), (3, true, 1), (4, true, 2), (5, true, 1), (7, true, 2), (8, true, 3), (9, true, 2), (11, true, 4), (12, true, 7), (15, true, 3), (16, true, 2), (17, true, 37), (18, true, 2), (19, true, 3), (21, true, 5), (22, true, 3), (23, true, 4), (24, true, 7), (26, true, 1), (27, true, 2), (28, true, 8), (29, true, 8), (30, true, 10), (31, true, 2), (32, true, 1), (33, true, 2), (34, true, 1), (35, true, 3), (36, true, 5), (37, true, 1), (39, true, 4), (41, true, 6), (43, true, 4), (44, true, 1), (45, true, 8), (46, true, 7), (47, true, 2), (48, true, 9), (50, true, 3), (51, true, 5), (52, true, 3), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 4), (60, true, 6), (61, true, 4), (62, true, 1), (63, true, 6), (64, true, 2), (66, true, 1), (67, true, 3), (68, true, 2), (69, true, 24), (70, true, 4), (71, true, 7), (73, true, 4), (74, true, 5), (75, true, 5), (76, false, 37)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 5), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 6), (1208, false, 5), (1220, false, 8), (1221, false, 8), (1222, false, 5), (1224, false, 5), (1225, false, 5), (1228, false, 6), (1229, false, 6), (1230, false, 5), (1236, false, 2), (1240, false, 2), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 1), (1284, false, 3), (1285, false, 3), (1292, false, 1), (1293, false, 1), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2), (1332, false, 2), (1348, false, 2), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse43_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
