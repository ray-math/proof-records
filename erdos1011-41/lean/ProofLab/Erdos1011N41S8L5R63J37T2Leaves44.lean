import ProofLab.Erdos1011N41S8L5R63J37T2Sparse44

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf88 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse44)
    (cert := [(0, true, 1), (2, true, 1), (3, true, 1), (4, true, 1), (6, true, 1), (8, true, 1), (15, true, 1), (17, true, 3), (19, true, 3), (23, true, 2), (24, true, 1), (25, true, 1), (27, true, 2), (28, true, 5), (42, true, 1), (43, true, 2), (45, true, 1), (57, true, 1), (59, true, 1), (60, true, 7), (64, true, 2), (65, true, 2), (66, true, 1), (67, true, 3), (68, false, 3)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1220, false, 1), (1224, false, 1), (1228, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1292, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1325, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1348, false, 1), (1352, false, 1), (1356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse44_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf89 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse44)
    (cert := [(0, true, 12), (1, true, 2), (2, true, 10), (3, true, 8), (5, true, 4), (7, true, 4), (9, true, 2), (10, true, 2), (11, true, 6), (12, true, 38), (13, true, 6), (14, true, 10), (15, true, 10), (16, true, 14), (18, true, 6), (20, true, 44), (21, true, 6), (22, true, 6), (24, true, 14), (26, true, 6), (27, true, 48), (28, true, 10), (29, true, 14), (30, true, 2), (31, true, 6), (32, true, 6), (33, true, 6), (34, true, 12), (35, true, 2), (36, true, 2), (37, true, 2), (38, true, 2), (39, true, 2), (40, true, 2), (41, true, 3), (42, true, 14), (43, true, 12), (44, true, 4), (45, true, 6), (46, true, 2), (47, true, 2), (48, true, 2), (49, true, 2), (50, true, 2), (51, true, 2), (52, true, 2), (53, true, 2), (54, true, 2), (55, true, 2), (56, true, 4), (58, true, 2), (60, true, 66), (61, true, 6), (63, true, 10), (64, true, 6), (65, true, 8), (66, true, 24), (68, true, 50), (69, false, 38)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 2), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1224, false, 2), (1225, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 2), (1284, false, 4), (1285, false, 4), (1286, false, 4), (1288, false, 2), (1289, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1326, false, 2), (1332, false, 2), (1334, false, 2), (1348, false, 2), (1349, false, 2), (1350, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse44_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
