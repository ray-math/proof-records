import ProofLab.Erdos1011N41S8L5R63J37T3Sparse42

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf84 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse42)
    (cert := [(0, true, 12), (1, true, 20), (2, true, 8), (3, true, 20), (4, true, 20), (5, true, 6), (9, true, 2), (10, true, 6), (11, true, 6), (12, true, 6), (20, true, 6), (23, true, 86), (24, true, 18), (25, true, 14), (27, true, 18), (29, true, 14), (34, true, 6), (36, true, 2), (38, true, 20), (39, true, 14), (42, true, 104), (43, true, 86), (44, true, 6), (47, true, 14), (48, true, 6), (51, true, 2), (54, true, 6), (59, true, 14), (61, true, 6), (63, true, 20), (65, true, 8), (72, true, 3), (73, true, 12), (74, true, 26), (75, true, 6), (76, true, 14), (83, true, 2), (87, true, 2), (88, true, 8), (89, true, 2), (91, true, 8), (92, true, 8), (93, true, 8), (97, true, 8), (98, true, 6), (100, true, 6), (102, true, 6), (103, true, 2), (104, true, 104), (105, false, 88), (106, true, 86), (107, true, 14), (109, false, 14), (111, true, 14), (112, true, 18), (113, true, 18), (114, true, 34)])
    (bcert := [(1189, false, 14), (1190, false, 14), (1192, false, 14), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 8), (1220, false, 14), (1222, false, 14), (1224, false, 14), (1228, false, 8), (1230, false, 8), (1236, false, 8), (1238, false, 8), (1240, false, 8), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 4), (1268, false, 6), (1270, false, 6), (1284, false, 6), (1286, false, 6), (1288, false, 6), (1292, false, 6), (1316, false, 6), (1318, false, 6), (1320, false, 6), (1332, false, 6), (1334, false, 6), (1348, false, 6), (1350, false, 6), (1352, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse42_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf85 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse42)
    (cert := [(0, true, 13), (3, true, 23), (4, true, 15), (6, true, 15), (7, true, 9), (8, true, 5), (9, true, 5), (10, true, 5), (12, true, 5), (13, true, 3), (14, true, 7), (15, true, 9), (16, true, 7), (17, true, 7), (18, true, 9), (19, true, 5), (20, true, 23), (21, true, 6), (22, true, 2), (23, true, 71), (24, true, 7), (25, true, 5), (26, true, 5), (27, true, 7), (28, true, 85), (30, true, 2), (31, true, 157), (32, true, 5), (33, true, 5), (35, true, 19), (37, true, 4), (39, true, 2), (40, true, 6), (41, true, 2), (42, true, 80), (43, true, 67), (44, true, 14), (45, true, 7), (46, true, 5), (47, true, 25), (48, true, 5), (49, true, 12), (50, true, 4), (52, true, 5), (53, true, 9), (55, true, 21), (56, true, 14), (57, true, 6), (58, true, 5), (60, true, 25), (62, true, 19), (64, true, 39), (66, true, 18), (67, true, 6), (68, true, 6), (69, true, 18), (70, true, 5), (71, true, 2), (73, true, 13), (74, true, 18), (75, true, 5), (76, true, 6), (77, true, 4), (78, true, 4), (79, true, 4), (80, true, 6), (81, true, 2), (82, true, 2), (83, true, 4), (84, true, 2), (85, true, 6), (86, true, 2), (88, true, 6), (90, true, 6), (91, true, 6), (92, true, 6), (93, true, 6), (94, true, 6), (95, true, 6), (96, true, 6), (98, true, 6), (99, true, 2), (101, true, 4), (102, true, 6), (104, true, 80), (105, false, 72), (106, true, 71), (107, true, 5), (110, false, 157), (111, false, 92)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1196, false, 6), (1197, false, 4), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1220, false, 6), (1222, false, 4), (1224, false, 6), (1228, false, 4), (1230, false, 4), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1262, false, 6), (1268, false, 6), (1270, false, 2), (1284, false, 6), (1286, false, 2), (1288, false, 6), (1292, false, 2), (1294, false, 2), (1316, false, 6), (1317, false, 4), (1318, false, 6), (1324, false, 6), (1325, false, 4), (1326, false, 6), (1332, false, 2), (1334, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse42_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
