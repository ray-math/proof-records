import ProofLab.Erdos1011N41S8L5R63J37T3Sparse40

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf80 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse40)
    (cert := [(0, true, 43), (1, true, 38), (2, true, 2), (3, true, 51), (5, true, 22), (6, true, 7), (7, true, 14), (8, true, 15), (9, true, 7), (10, true, 8), (11, true, 14), (12, true, 14), (13, true, 1), (14, true, 7), (15, true, 7), (16, true, 7), (17, true, 14), (20, true, 162), (22, true, 7), (23, true, 25), (24, true, 7), (26, true, 263), (29, true, 25), (30, true, 39), (31, true, 14), (32, true, 4), (34, true, 29), (35, true, 141), (36, true, 119), (37, true, 6), (38, true, 15), (39, true, 18), (40, true, 21), (44, true, 14), (46, true, 46), (48, true, 39), (49, true, 29), (50, true, 18), (52, true, 7), (53, true, 7), (54, true, 32), (56, true, 11), (58, true, 29), (60, true, 29), (61, true, 36), (63, true, 7), (64, true, 43), (65, true, 51), (66, true, 14), (67, true, 29), (70, true, 25), (71, true, 4), (72, true, 29), (73, true, 4), (75, true, 25), (76, true, 25), (77, true, 29), (78, true, 4), (80, true, 4), (82, true, 4), (84, true, 29), (85, true, 29), (86, true, 29), (87, true, 25), (88, true, 25), (89, true, 4), (93, true, 4), (94, true, 4), (96, true, 141), (97, false, 119), (98, true, 162), (99, true, 25), (101, false, 29), (102, true, 39), (103, false, 270)])
    (bcert := [(1189, false, 29), (1190, false, 29), (1192, false, 29), (1193, false, 21), (1196, false, 29), (1197, false, 29), (1198, false, 29), (1204, false, 29), (1206, false, 29), (1220, false, 29), (1221, false, 21), (1222, false, 29), (1224, false, 29), (1225, false, 21), (1228, false, 29), (1229, false, 21), (1230, false, 29), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1324, false, 4), (1325, false, 4), (1326, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf81 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse40)
    (cert := [(0, true, 82), (1, true, 46), (2, true, 8), (3, true, 99), (4, true, 10), (5, true, 55), (7, true, 38), (10, true, 10), (11, true, 23), (12, true, 28), (14, true, 19), (15, true, 19), (16, true, 19), (17, true, 38), (18, true, 5), (19, true, 2), (20, true, 351), (21, true, 231), (23, true, 37), (24, true, 19), (25, true, 10), (27, true, 61), (28, true, 17), (30, true, 82), (31, true, 38), (32, true, 10), (33, true, 34), (35, true, 334), (36, true, 279), (38, true, 57), (39, true, 38), (40, true, 38), (41, true, 19), (42, true, 27), (43, true, 38), (45, true, 53), (46, true, 4), (47, true, 55), (50, true, 38), (51, true, 17), (52, true, 38), (54, true, 76), (55, true, 17), (56, true, 46), (57, true, 17), (59, true, 34), (62, true, 19), (63, true, 19), (64, true, 89), (65, true, 92), (66, true, 38), (67, true, 44), (68, true, 7), (69, true, 10), (70, true, 17), (71, true, 10), (72, true, 34), (74, true, 27), (76, true, 17), (79, true, 17), (81, true, 17), (82, true, 27), (83, true, 17), (85, true, 34), (87, true, 27), (88, true, 10), (90, true, 17), (91, true, 17), (92, true, 7), (95, true, 10), (96, true, 334), (97, false, 279), (98, true, 351), (99, true, 37), (101, false, 44), (102, true, 82), (103, true, 42), (104, false, 250)])
    (bcert := [(1189, false, 44), (1190, false, 44), (1192, false, 44), (1193, false, 27), (1196, false, 44), (1197, false, 10), (1198, false, 44), (1204, false, 44), (1206, false, 44), (1208, false, 34), (1220, false, 44), (1221, false, 34), (1222, false, 10), (1224, false, 37), (1225, false, 27), (1228, false, 10), (1230, false, 10), (1236, false, 27), (1240, false, 27), (1252, false, 17), (1253, false, 17), (1254, false, 17), (1256, false, 17), (1257, false, 17), (1260, false, 17), (1262, false, 17), (1268, false, 17), (1272, false, 17), (1284, false, 17), (1285, false, 17), (1288, false, 17), (1289, false, 17), (1300, false, 17), (1304, false, 17), (1316, false, 17), (1317, false, 7), (1320, false, 10), (1348, false, 17), (1349, false, 7), (1352, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse40_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
