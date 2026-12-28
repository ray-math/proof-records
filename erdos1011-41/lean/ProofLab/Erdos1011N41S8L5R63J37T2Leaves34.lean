import ProofLab.Erdos1011N41S8L5R63J37T2Sparse34

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf68 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse34)
    (cert := [(0, true, 6), (1, true, 3), (2, true, 6), (4, true, 6), (5, true, 9), (6, true, 9), (7, true, 3), (8, true, 9), (9, true, 3), (12, true, 5), (13, true, 52), (14, true, 6), (18, true, 30), (19, true, 4), (20, true, 24), (22, true, 6), (24, true, 5), (25, true, 12), (26, true, 31), (27, true, 9), (28, true, 3), (29, true, 3), (30, true, 7), (32, true, 4), (33, true, 9), (34, true, 3), (35, true, 9), (36, true, 9), (37, true, 6), (38, true, 15), (39, true, 14), (42, true, 4), (43, true, 6), (44, true, 5), (45, true, 3), (46, true, 4), (47, true, 9), (48, true, 3), (49, true, 9), (50, true, 9), (51, true, 2), (52, true, 9), (53, true, 1), (54, true, 2), (55, true, 3), (57, true, 4), (58, true, 2), (60, true, 3), (61, true, 52), (62, true, 5), (63, false, 52), (65, true, 10), (66, true, 6), (67, true, 30), (68, false, 24)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1193, false, 9), (1196, false, 12), (1197, false, 9), (1198, false, 12), (1204, false, 12), (1206, false, 6), (1208, false, 9), (1220, false, 12), (1221, false, 9), (1224, false, 12), (1225, false, 9), (1228, false, 9), (1229, false, 6), (1236, false, 9), (1240, false, 9), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 5), (1260, false, 5), (1262, false, 3), (1268, false, 5), (1272, false, 2), (1284, false, 5), (1285, false, 5), (1288, false, 5), (1289, false, 5), (1292, false, 3), (1300, false, 2), (1304, false, 2), (1316, false, 3), (1320, false, 3), (1324, false, 2), (1332, false, 3), (1348, false, 3), (1352, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf69 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse34)
    (cert := [(0, true, 1), (2, true, 2), (3, true, 1), (5, true, 2), (10, true, 3), (11, true, 1), (13, true, 8), (14, true, 1), (15, true, 2), (16, true, 1), (17, true, 1), (18, true, 6), (21, true, 1), (23, true, 4), (24, true, 2), (25, true, 1), (29, true, 2), (30, true, 5), (31, true, 1), (32, true, 1), (33, true, 1), (35, true, 1), (36, true, 2), (37, true, 3), (38, true, 1), (39, true, 2), (40, true, 1), (41, true, 1), (44, true, 2), (46, true, 1), (47, true, 1), (49, true, 1), (50, true, 2), (52, true, 1), (54, true, 1), (56, true, 1), (59, true, 1), (61, true, 1), (63, false, 8), (65, true, 8), (66, true, 4), (67, true, 6), (68, true, 1), (69, false, 4)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 1), (1196, false, 2), (1197, false, 1), (1198, false, 1), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 2), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1229, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1317, false, 1), (1324, false, 1), (1348, false, 1), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse34_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
