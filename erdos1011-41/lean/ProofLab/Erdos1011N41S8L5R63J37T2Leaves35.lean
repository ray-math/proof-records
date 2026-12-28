import ProofLab.Erdos1011N41S8L5R63J37T2Sparse35

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse35)
    (cert := [(0, true, 32), (1, true, 3), (2, true, 46), (3, true, 8), (4, true, 13), (5, true, 32), (9, true, 10), (10, true, 18), (11, true, 13), (12, true, 13), (13, true, 8), (14, true, 13), (15, true, 8), (17, true, 5), (20, true, 122), (22, true, 13), (23, true, 18), (24, true, 32), (25, true, 8), (27, true, 13), (28, true, 8), (31, true, 32), (32, true, 5), (34, true, 18), (35, true, 18), (36, true, 14), (39, true, 31), (40, true, 5), (42, true, 19), (43, true, 5), (44, true, 7), (46, true, 26), (47, true, 19), (48, true, 19), (49, true, 25), (50, true, 26), (53, true, 5), (55, true, 5), (57, true, 15), (58, true, 8), (62, true, 14), (65, true, 4), (67, true, 5), (68, true, 46), (69, true, 32), (70, true, 18), (71, true, 28), (75, true, 14), (83, true, 14), (86, true, 14), (88, true, 14), (90, true, 14), (93, false, 135), (95, true, 32), (96, true, 50), (97, true, 32), (98, true, 18), (99, true, 18)])
    (bcert := [(1188, false, 28), (1189, false, 28), (1190, false, 28), (1192, false, 28), (1193, false, 14), (1196, false, 28), (1197, false, 14), (1198, false, 28), (1204, false, 28), (1206, false, 28), (1208, false, 28), (1220, false, 28), (1221, false, 28), (1222, false, 14), (1224, false, 14), (1225, false, 14), (1228, false, 14), (1229, false, 14), (1230, false, 14), (1236, false, 14), (1240, false, 14), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 14), (1260, false, 14), (1262, false, 14), (1268, false, 14), (1272, false, 14), (1284, false, 14), (1285, false, 14), (1288, false, 14), (1289, false, 14), (1300, false, 14), (1304, false, 14), (1316, false, 14), (1317, false, 14), (1318, false, 14), (1324, false, 14), (1326, false, 14), (1348, false, 14), (1349, false, 14)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse35)
    (cert := [(0, true, 20), (1, true, 4), (2, true, 20), (3, true, 4), (5, true, 4), (6, true, 12), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 4), (11, true, 2), (12, true, 2), (14, true, 2), (16, true, 1), (17, true, 4), (18, true, 1), (19, true, 4), (21, true, 20), (22, true, 2), (26, true, 50), (29, true, 8), (30, true, 96), (33, true, 4), (37, true, 8), (38, true, 6), (41, true, 4), (42, true, 18), (43, true, 18), (44, true, 20), (45, true, 4), (48, true, 6), (51, true, 4), (52, true, 16), (54, true, 12), (56, true, 12), (59, true, 16), (60, true, 10), (61, true, 8), (63, true, 8), (64, true, 18), (66, true, 2), (68, true, 12), (69, true, 12), (70, true, 4), (71, true, 23), (72, true, 1), (73, true, 1), (74, true, 8), (76, true, 8), (77, true, 16), (78, true, 8), (79, true, 8), (80, true, 8), (81, true, 8), (82, true, 8), (83, true, 8), (84, true, 16), (85, true, 8), (86, true, 15), (87, true, 8), (89, true, 8), (91, true, 50), (92, true, 4), (93, true, 18), (94, false, 52), (95, false, 96)])
    (bcert := [(1188, false, 15), (1189, false, 15), (1190, false, 15), (1192, false, 15), (1193, false, 15), (1196, false, 15), (1197, false, 15), (1198, false, 15), (1204, false, 15), (1206, false, 15), (1220, false, 15), (1221, false, 7), (1222, false, 15), (1224, false, 7), (1225, false, 7), (1228, false, 15), (1229, false, 7), (1230, false, 15), (1236, false, 7), (1238, false, 7), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 8), (1260, false, 8), (1261, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1284, false, 8), (1286, false, 8), (1292, false, 8), (1294, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
