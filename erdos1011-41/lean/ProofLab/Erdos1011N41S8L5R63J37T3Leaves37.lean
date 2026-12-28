import ProofLab.Erdos1011N41S8L5R63J37T3Sparse37

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf74 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse37)
    (cert := [(0, true, 82), (1, true, 8), (2, true, 99), (3, true, 10), (4, true, 55), (6, true, 38), (7, true, 10), (9, true, 28), (10, true, 23), (11, true, 65), (12, true, 19), (13, true, 19), (14, true, 38), (16, true, 5), (17, true, 2), (18, true, 305), (19, true, 231), (21, true, 37), (23, true, 19), (24, true, 10), (26, true, 61), (27, true, 17), (28, true, 82), (29, true, 38), (30, true, 10), (34, true, 34), (35, true, 288), (36, true, 233), (38, true, 57), (39, true, 38), (40, true, 38), (41, true, 19), (42, true, 27), (44, true, 38), (46, true, 53), (47, true, 4), (49, true, 55), (50, true, 38), (51, true, 17), (52, true, 19), (53, true, 19), (54, true, 76), (56, true, 17), (57, true, 46), (59, true, 17), (61, true, 34), (63, true, 19), (65, true, 19), (66, true, 89), (67, true, 92), (68, true, 38), (69, true, 44), (70, true, 46), (72, true, 7), (73, true, 10), (74, true, 17), (75, true, 10), (77, true, 34), (78, true, 27), (79, true, 17), (80, true, 17), (81, true, 17), (82, true, 27), (83, true, 17), (84, true, 34), (85, true, 27), (86, true, 10), (87, true, 17), (88, true, 17), (90, true, 7), (91, true, 10), (92, true, 288), (93, false, 233), (94, true, 305), (95, true, 37), (96, false, 90), (97, true, 82), (98, true, 42), (99, false, 250)])
    (bcert := [(1188, false, 44), (1189, false, 44), (1192, false, 44), (1193, false, 27), (1196, false, 44), (1197, false, 10), (1198, false, 44), (1204, false, 44), (1206, false, 44), (1208, false, 34), (1220, false, 44), (1221, false, 34), (1222, false, 10), (1224, false, 37), (1225, false, 27), (1228, false, 10), (1230, false, 10), (1236, false, 27), (1240, false, 27), (1252, false, 17), (1253, false, 17), (1254, false, 17), (1256, false, 17), (1257, false, 17), (1260, false, 17), (1262, false, 17), (1268, false, 17), (1272, false, 17), (1284, false, 17), (1285, false, 17), (1288, false, 17), (1289, false, 17), (1300, false, 17), (1304, false, 17), (1316, false, 17), (1317, false, 7), (1320, false, 10), (1348, false, 17), (1349, false, 7), (1352, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse37_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf75 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse37)
    (cert := [(0, true, 16), (1, true, 6), (2, true, 16), (3, true, 2), (4, true, 12), (5, true, 3), (6, true, 10), (7, true, 2), (8, true, 2), (10, true, 4), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 2), (18, true, 60), (20, true, 6), (21, true, 6), (22, true, 38), (25, true, 2), (26, true, 8), (28, true, 16), (29, true, 10), (31, true, 2), (32, true, 2), (33, true, 2), (35, true, 58), (36, true, 46), (37, true, 11), (38, true, 4), (39, true, 10), (41, true, 15), (43, true, 4), (45, true, 10), (46, true, 9), (47, true, 6), (48, true, 10), (50, true, 10), (52, true, 7), (53, true, 3), (54, true, 20), (55, true, 2), (58, true, 9), (60, true, 2), (62, true, 2), (64, true, 5), (65, true, 5), (66, true, 16), (67, true, 18), (68, true, 10), (69, true, 4), (71, true, 2), (73, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 4), (81, true, 2), (82, true, 4), (83, true, 2), (84, true, 2), (85, true, 2), (86, true, 2), (88, true, 2), (89, true, 2), (91, true, 2), (92, true, 58), (93, false, 46), (94, true, 60), (95, true, 6), (96, false, 4), (97, true, 16), (98, true, 3), (99, true, 1), (100, false, 43)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1192, false, 4), (1193, false, 2), (1196, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 2), (1220, false, 4), (1221, false, 2), (1222, false, 2), (1224, false, 4), (1225, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 2), (1260, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1285, false, 2), (1288, false, 2), (1289, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1318, false, 2), (1320, false, 2), (1348, false, 2), (1352, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse37_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
