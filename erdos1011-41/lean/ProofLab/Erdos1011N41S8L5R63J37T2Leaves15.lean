import ProofLab.Erdos1011N41S8L5R63J37T2Sparse15

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf30 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse15)
    (cert := [(0, true, 2), (3, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (9, true, 7), (11, true, 7), (15, true, 1), (16, true, 1), (17, true, 1), (18, true, 2), (19, true, 1), (21, true, 1), (22, true, 2), (23, true, 1), (24, true, 1), (27, true, 8), (32, true, 1), (35, true, 1), (37, true, 1), (39, true, 1), (44, true, 1), (49, true, 1), (50, true, 1), (54, true, 2), (55, true, 1), (56, true, 8), (57, true, 1), (58, true, 3), (59, true, 1), (60, true, 1), (61, true, 9), (62, false, 7)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1228, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1292, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1321, false, 1), (1324, false, 1), (1332, false, 1), (1334, false, 1), (1336, false, 1), (1348, false, 1), (1356, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf31 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse15)
    (cert := [(0, true, 8), (1, true, 3), (2, true, 3), (4, true, 8), (5, true, 3), (7, true, 6), (8, true, 3), (10, true, 3), (12, true, 22), (13, true, 28), (14, true, 22), (17, true, 3), (18, true, 30), (19, true, 5), (20, true, 3), (22, true, 8), (23, true, 3), (24, true, 27), (25, true, 8), (26, true, 2), (27, true, 27), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 5), (33, true, 11), (34, true, 8), (35, true, 7), (36, true, 3), (38, true, 3), (40, true, 2), (41, true, 2), (42, true, 2), (43, true, 5), (45, true, 2), (46, true, 2), (47, true, 3), (48, true, 5), (51, true, 3), (54, true, 8), (55, true, 3), (56, true, 27), (58, true, 35), (59, true, 3), (60, true, 35), (61, true, 9), (62, true, 50), (63, false, 22)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 5), (1196, false, 5), (1198, false, 2), (1204, false, 5), (1206, false, 2), (1208, false, 5), (1220, false, 5), (1221, false, 5), (1222, false, 5), (1224, false, 5), (1225, false, 5), (1236, false, 5), (1238, false, 2), (1240, false, 5), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 2), (1260, false, 5), (1262, false, 2), (1268, false, 5), (1270, false, 5), (1272, false, 5), (1284, false, 5), (1285, false, 5), (1286, false, 5), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1302, false, 2), (1304, false, 2), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1324, false, 3), (1348, false, 3), (1349, false, 3), (1350, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse15_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
