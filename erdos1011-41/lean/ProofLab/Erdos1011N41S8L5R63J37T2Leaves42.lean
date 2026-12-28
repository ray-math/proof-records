import ProofLab.Erdos1011N41S8L5R63J37T2Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse42)
    (cert := [(1, true, 1), (2, true, 1), (3, true, 1), (5, true, 1), (14, true, 4), (16, true, 4), (19, true, 1), (20, true, 4), (24, true, 1), (25, true, 4), (27, true, 4), (29, true, 5), (33, true, 1), (35, true, 1), (39, true, 1), (41, true, 1), (42, true, 1), (43, true, 1), (47, true, 1), (49, true, 2), (53, true, 1), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 1), (58, true, 1), (59, true, 1), (60, true, 1), (65, true, 1), (67, true, 9), (68, true, 1), (69, true, 4), (71, true, 1), (72, false, 4), (73, true, 4), (74, false, 4)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse42_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse42)
    (cert := [(0, true, 90), (1, true, 140), (2, true, 80), (4, true, 10), (6, true, 30), (7, true, 30), (8, true, 40), (9, true, 15), (10, true, 15), (11, true, 15), (12, true, 30), (13, true, 74), (14, true, 120), (15, true, 6), (17, true, 30), (18, true, 50), (19, true, 30), (20, true, 295), (21, true, 15), (22, true, 80), (23, true, 6), (24, true, 110), (25, true, 205), (26, true, 6), (27, true, 15), (28, true, 75), (29, true, 255), (30, true, 10), (31, true, 30), (32, true, 45), (33, true, 60), (34, true, 6), (36, true, 6), (37, true, 18), (38, true, 18), (40, true, 10), (43, true, 50), (44, true, 6), (45, true, 9), (46, true, 130), (47, true, 100), (48, true, 30), (49, true, 100), (50, true, 30), (51, true, 50), (52, true, 10), (53, true, 30), (56, true, 10), (58, true, 50), (59, true, 50), (61, true, 10), (62, true, 30), (63, true, 20), (64, true, 40), (66, true, 10), (67, true, 300), (68, true, 30), (69, true, 280), (70, true, 65), (71, true, 110), (72, false, 250), (73, true, 194), (74, true, 30)])
    (bcert := [(1188, false, 50), (1189, false, 50), (1190, false, 50), (1192, false, 50), (1193, false, 50), (1196, false, 50), (1197, false, 20), (1198, false, 50), (1204, false, 50), (1208, false, 50), (1220, false, 50), (1221, false, 50), (1222, false, 30), (1224, false, 50), (1225, false, 50), (1228, false, 30), (1229, false, 20), (1230, false, 30), (1236, false, 50), (1240, false, 50), (1252, false, 100), (1253, false, 100), (1254, false, 100), (1256, false, 100), (1257, false, 50), (1260, false, 100), (1261, false, 50), (1262, false, 100), (1268, false, 100), (1270, false, 100), (1272, false, 90), (1284, false, 100), (1285, false, 90), (1286, false, 50), (1288, false, 60), (1289, false, 50), (1292, false, 50), (1293, false, 40), (1294, false, 50), (1300, false, 50), (1304, false, 50), (1316, false, 50), (1317, false, 40), (1318, false, 20), (1320, false, 10), (1324, false, 20), (1326, false, 20), (1348, false, 50), (1349, false, 40), (1352, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse42_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
