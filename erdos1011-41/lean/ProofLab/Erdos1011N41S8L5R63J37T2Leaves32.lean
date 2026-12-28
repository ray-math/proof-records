import ProofLab.Erdos1011N41S8L5R63J37T2Sparse32

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf64 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse32)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 3), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 1), (8, true, 1), (16, true, 5), (17, true, 10), (19, true, 3), (21, true, 8), (23, true, 6), (26, true, 1), (29, true, 2), (30, true, 10), (31, true, 1), (34, true, 1), (35, true, 1), (36, true, 2), (37, true, 1), (39, true, 2), (42, true, 1), (44, true, 2), (46, true, 2), (47, true, 2), (50, true, 2), (51, true, 4), (53, true, 4), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 1), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 1), (63, true, 2), (64, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 12), (70, true, 5), (71, false, 10), (73, true, 4), (74, false, 3), (75, true, 8), (77, false, 6)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 2), (1196, false, 3), (1197, false, 2), (1198, false, 3), (1204, false, 3), (1206, false, 2), (1208, false, 2), (1220, false, 3), (1221, false, 2), (1224, false, 3), (1225, false, 2), (1228, false, 1), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1261, false, 1), (1262, false, 2), (1268, false, 2), (1272, false, 1), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1292, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1320, false, 1), (1332, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse32_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf65 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse32)
    (cert := [(0, true, 8), (1, true, 1), (2, true, 8), (4, true, 2), (8, true, 2), (9, true, 2), (10, true, 2), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (15, true, 22), (16, true, 5), (17, true, 23), (18, true, 1), (19, true, 3), (20, true, 1), (21, true, 2), (22, true, 2), (24, true, 24), (25, true, 4), (27, true, 3), (28, true, 2), (29, true, 23), (31, true, 5), (32, true, 1), (33, true, 2), (34, true, 7), (35, true, 7), (36, true, 8), (37, true, 2), (38, true, 2), (39, true, 6), (40, true, 2), (41, true, 4), (43, true, 6), (45, true, 7), (46, true, 6), (47, true, 6), (48, true, 1), (49, true, 1), (50, true, 8), (51, true, 8), (52, true, 2), (53, true, 12), (55, true, 6), (57, true, 6), (58, true, 6), (59, true, 6), (60, true, 6), (61, true, 6), (62, true, 6), (63, true, 6), (65, true, 6), (69, true, 20), (70, true, 5), (71, false, 24), (73, true, 19), (74, false, 3), (75, true, 2), (76, false, 22), (77, true, 28)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1193, false, 6), (1196, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 6), (1220, false, 6), (1221, false, 6), (1224, false, 6), (1225, false, 6), (1236, false, 6), (1240, false, 6), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1300, false, 6), (1304, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse32_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
