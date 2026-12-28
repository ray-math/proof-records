import ProofLab.Erdos1011N41S8L5R63J37T2Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse39)
    (cert := [(0, true, 48), (1, true, 56), (2, true, 64), (3, true, 24), (4, true, 2), (5, true, 8), (6, true, 8), (7, true, 8), (8, true, 8), (9, true, 24), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 10), (15, true, 174), (16, true, 64), (17, true, 2), (19, true, 162), (20, true, 2), (21, true, 2), (22, true, 4), (23, true, 6), (25, true, 166), (26, true, 8), (27, true, 2), (28, true, 26), (29, true, 64), (30, true, 64), (31, true, 384), (32, true, 154), (36, true, 40), (37, true, 2), (38, true, 26), (39, true, 4), (40, true, 6), (41, true, 34), (42, true, 18), (43, true, 40), (45, true, 40), (46, true, 42), (47, true, 1), (48, true, 3), (49, true, 48), (50, true, 62), (51, true, 8), (52, true, 80), (55, true, 16), (56, true, 40), (57, true, 16), (58, true, 16), (59, true, 16), (60, true, 40), (61, true, 40), (62, true, 40), (63, true, 40), (64, true, 40), (65, true, 40), (67, true, 16), (68, true, 504), (69, true, 174), (70, true, 64), (71, true, 162), (72, false, 168), (73, false, 162)])
    (bcert := [(1188, false, 40), (1189, false, 40), (1190, false, 40), (1192, false, 40), (1193, false, 24), (1196, false, 40), (1197, false, 40), (1198, false, 40), (1204, false, 40), (1206, false, 40), (1220, false, 40), (1221, false, 24), (1222, false, 40), (1224, false, 40), (1225, false, 24), (1228, false, 40), (1229, false, 24), (1230, false, 40), (1252, false, 40), (1253, false, 40), (1254, false, 40), (1256, false, 40), (1257, false, 24), (1260, false, 40), (1261, false, 40), (1262, false, 40), (1268, false, 40), (1270, false, 40), (1284, false, 40), (1285, false, 24), (1286, false, 40), (1288, false, 40), (1289, false, 24), (1292, false, 40), (1293, false, 24), (1294, false, 40)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse39)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 5), (3, true, 3), (5, true, 3), (9, true, 2), (14, true, 1), (15, true, 18), (16, true, 4), (18, true, 5), (24, true, 1), (25, true, 13), (28, true, 2), (29, true, 4), (30, true, 9), (33, true, 1), (34, true, 1), (35, true, 18), (38, true, 2), (41, true, 2), (42, true, 3), (44, true, 1), (49, true, 2), (50, true, 5), (52, true, 5), (53, true, 1), (54, true, 1), (55, true, 2), (57, true, 2), (58, true, 2), (59, true, 3), (61, true, 1), (63, true, 2), (64, true, 2), (65, true, 1), (66, true, 1), (67, true, 3), (68, true, 13), (69, true, 18), (70, true, 4), (72, false, 13), (73, true, 20), (74, false, 5)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1196, false, 3), (1197, false, 2), (1198, false, 3), (1204, false, 3), (1206, false, 3), (1208, false, 2), (1220, false, 3), (1222, false, 2), (1224, false, 3), (1228, false, 2), (1230, false, 2), (1236, false, 2), (1238, false, 1), (1240, false, 2), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1261, false, 2), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 2), (1284, false, 3), (1286, false, 2), (1288, false, 3), (1292, false, 2), (1294, false, 2), (1300, false, 2), (1302, false, 1), (1304, false, 2), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
