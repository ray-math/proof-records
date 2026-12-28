import ProofLab.Erdos1011N41S8L5R63J37T2Sparse38

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf76 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse38)
    (cert := [(0, true, 58), (1, true, 44), (2, true, 16), (3, true, 4), (4, true, 12), (5, true, 16), (7, true, 6), (8, true, 6), (9, true, 6), (11, true, 1), (12, true, 18), (15, true, 1), (16, true, 3), (17, true, 1), (18, true, 6), (19, true, 6), (20, true, 228), (22, true, 24), (23, true, 12), (24, true, 24), (25, true, 12), (26, true, 12), (27, true, 12), (28, true, 24), (29, true, 26), (30, true, 24), (31, true, 32), (32, true, 14), (33, true, 36), (34, true, 12), (35, true, 36), (36, true, 36), (37, true, 44), (38, true, 12), (39, true, 18), (40, true, 12), (41, true, 26), (42, true, 12), (43, true, 12), (44, true, 18), (46, true, 6), (47, true, 8), (48, true, 26), (49, true, 28), (50, true, 32), (51, true, 6), (53, true, 58), (54, true, 62), (55, true, 12), (56, true, 1), (58, true, 29), (59, true, 2), (61, true, 23), (62, true, 23), (63, true, 25), (64, true, 23), (66, true, 25), (67, true, 2), (68, true, 25), (69, true, 27), (70, true, 25), (71, true, 2), (72, true, 25), (73, true, 27), (76, true, 2), (77, true, 2), (78, true, 98), (81, false, 234), (83, true, 36), (84, true, 46), (85, true, 18), (86, true, 24), (87, false, 30)])
    (bcert := [(1188, false, 27), (1189, false, 27), (1190, false, 27), (1192, false, 27), (1193, false, 25), (1196, false, 27), (1197, false, 27), (1198, false, 27), (1204, false, 27), (1206, false, 25), (1220, false, 27), (1221, false, 25), (1222, false, 25), (1224, false, 27), (1225, false, 25), (1228, false, 25), (1229, false, 23), (1230, false, 25), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1257, false, 2), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 2), (1284, false, 4), (1285, false, 2), (1286, false, 2), (1288, false, 4), (1289, false, 2), (1292, false, 2), (1294, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2), (1332, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf77 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse38)
    (cert := [(0, true, 57), (1, true, 104), (2, true, 71), (3, true, 16), (4, true, 24), (5, true, 7), (6, true, 33), (7, true, 12), (8, true, 12), (9, true, 12), (10, true, 6), (13, true, 24), (14, true, 88), (16, true, 6), (18, true, 12), (19, true, 12), (20, true, 228), (21, true, 23), (22, true, 17), (23, true, 57), (24, true, 29), (26, true, 57), (27, true, 88), (29, true, 23), (30, true, 17), (31, true, 63), (32, true, 63), (33, true, 53), (35, true, 53), (36, true, 53), (37, true, 104), (38, true, 24), (39, true, 36), (40, true, 55), (41, true, 25), (45, true, 24), (47, true, 8), (49, true, 31), (50, true, 25), (52, true, 12), (53, true, 55), (54, true, 40), (55, true, 24), (57, true, 6), (58, true, 41), (60, true, 17), (61, true, 17), (63, true, 17), (64, true, 17), (65, true, 25), (66, true, 25), (67, true, 8), (69, true, 25), (70, true, 25), (71, true, 8), (72, true, 25), (74, true, 33), (75, true, 25), (76, true, 8), (77, true, 8), (78, true, 174), (81, false, 240), (83, true, 86), (84, true, 126), (85, true, 17), (86, true, 145), (87, true, 112)])
    (bcert := [(1188, false, 33), (1189, false, 33), (1190, false, 33), (1192, false, 33), (1193, false, 25), (1196, false, 33), (1197, false, 33), (1198, false, 33), (1204, false, 33), (1220, false, 33), (1221, false, 25), (1222, false, 25), (1224, false, 33), (1225, false, 25), (1228, false, 25), (1229, false, 17), (1230, false, 25), (1236, false, 33), (1252, false, 16), (1253, false, 16), (1254, false, 16), (1256, false, 16), (1257, false, 8), (1260, false, 16), (1261, false, 16), (1262, false, 16), (1268, false, 16), (1284, false, 16), (1285, false, 8), (1286, false, 8), (1288, false, 16), (1289, false, 8), (1292, false, 8), (1294, false, 8), (1300, false, 16), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1320, false, 8), (1324, false, 8), (1325, false, 8), (1326, false, 8), (1332, false, 8), (1348, false, 8), (1352, false, 8), (1364, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse38_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
