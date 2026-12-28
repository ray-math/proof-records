import ProofLab.Erdos1011N41S8L5R63J37T3Sparse39

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf78 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse39)
    (cert := [(0, true, 11), (1, true, 10), (3, true, 15), (5, true, 7), (7, true, 10), (9, true, 9), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 3), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (19, true, 3), (20, true, 3), (21, true, 3), (22, true, 9), (23, true, 35), (24, true, 3), (25, true, 3), (26, true, 3), (27, true, 3), (29, true, 77), (31, true, 6), (32, true, 95), (33, true, 5), (35, true, 3), (36, true, 11), (38, true, 4), (40, true, 4), (41, true, 6), (43, true, 6), (44, true, 46), (45, true, 33), (46, true, 2), (47, true, 7), (48, true, 3), (49, true, 11), (50, true, 9), (53, true, 3), (54, true, 3), (56, true, 9), (57, true, 6), (58, true, 8), (59, true, 3), (60, true, 13), (62, true, 11), (63, true, 19), (65, true, 10), (67, true, 6), (68, true, 6), (70, true, 14), (72, true, 3), (74, true, 9), (75, true, 10), (76, true, 3), (77, true, 8), (79, true, 6), (80, true, 2), (82, true, 2), (84, true, 4), (86, true, 4), (87, true, 6), (88, true, 6), (90, true, 2), (92, true, 8), (94, true, 4), (96, true, 2), (97, true, 4), (99, true, 4), (101, true, 6), (102, true, 6), (103, true, 8), (104, true, 6), (105, true, 6), (106, true, 2), (108, true, 2), (109, true, 2), (110, true, 46), (111, false, 36), (112, true, 35), (113, true, 3), (115, false, 8), (116, false, 95), (117, false, 80)])
    (bcert := [(1189, false, 8), (1190, false, 8), (1192, false, 8), (1193, false, 4), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1220, false, 8), (1221, false, 2), (1222, false, 8), (1224, false, 6), (1225, false, 2), (1228, false, 8), (1229, false, 2), (1230, false, 8), (1236, false, 2), (1238, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf79 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse39)
    (cert := [(0, true, 10), (1, true, 14), (2, true, 6), (3, true, 14), (4, true, 8), (5, true, 14), (6, true, 2), (8, true, 8), (11, true, 10), (14, true, 2), (15, true, 2), (17, true, 10), (20, true, 10), (21, true, 10), (22, true, 20), (23, true, 78), (25, true, 14), (26, true, 10), (28, true, 4), (30, true, 14), (32, true, 202), (33, true, 10), (34, true, 4), (35, true, 10), (36, true, 20), (37, true, 4), (38, true, 4), (39, true, 4), (42, true, 4), (44, true, 88), (45, true, 78), (47, true, 10), (48, true, 10), (49, true, 24), (50, true, 8), (51, true, 2), (52, true, 4), (55, true, 10), (59, true, 14), (60, true, 24), (61, true, 4), (62, true, 24), (63, true, 34), (64, true, 4), (65, true, 14), (66, true, 4), (67, true, 4), (69, true, 4), (71, true, 14), (73, true, 5), (74, true, 14), (76, true, 10), (77, true, 4), (78, true, 4), (81, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (87, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (93, true, 4), (94, true, 4), (95, true, 4), (96, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (107, true, 4), (110, true, 88), (111, false, 92), (112, true, 78), (113, true, 14), (115, false, 4), (116, false, 202), (117, true, 14)])
    (bcert := [(1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1228, false, 4), (1229, false, 4), (1230, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse39_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
