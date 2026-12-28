import ProofLab.Erdos1011N41S8L5R63J37T3Sparse10

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf20 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse10)
    (cert := [(0, true, 210), (1, true, 749), (2, true, 294), (4, true, 126), (5, true, 154), (6, true, 126), (8, true, 259), (9, true, 28), (11, true, 4), (12, true, 42), (13, true, 42), (15, true, 168), (16, true, 35), (17, true, 4), (19, true, 35), (21, true, 35), (22, true, 84), (23, true, 4), (26, true, 34), (27, true, 2), (28, true, 38), (32, true, 84), (34, true, 84), (35, true, 84), (36, true, 1540), (37, true, 35), (39, true, 4), (40, true, 35), (42, true, 1551), (43, true, 238), (44, true, 378), (45, true, 4), (46, true, 336), (47, true, 4), (48, true, 74), (51, true, 84), (54, true, 84), (55, true, 1397), (56, true, 105), (57, true, 4), (58, true, 158), (61, true, 105), (63, true, 70), (64, true, 1187), (67, true, 70), (68, true, 84), (69, true, 4), (70, true, 158), (72, true, 40), (73, true, 34), (74, true, 228), (77, true, 123), (79, true, 84), (81, true, 84), (83, true, 123), (84, true, 4), (85, true, 31), (87, true, 210), (88, true, 290), (89, true, 42), (92, true, 84), (93, true, 84), (95, true, 84), (96, true, 84), (97, true, 84), (98, true, 84), (99, true, 84), (100, true, 84), (101, true, 84), (102, true, 84), (103, true, 84), (104, true, 84), (105, true, 84), (106, true, 84), (107, true, 84), (108, true, 84), (109, true, 84), (111, true, 84), (112, true, 1397), (113, false, 4), (114, false, 1540), (115, false, 238), (116, false, 4), (117, true, 1516), (118, false, 336), (119, true, 378), (120, false, 1292)])
    (bcert := [(1188, false, 84), (1189, false, 84), (1190, false, 84), (1192, false, 84), (1196, false, 84), (1197, false, 84), (1198, false, 84), (1204, false, 84), (1206, false, 84), (1220, false, 84), (1222, false, 84), (1224, false, 84), (1228, false, 84), (1230, false, 84), (1252, false, 84), (1253, false, 84), (1254, false, 84), (1256, false, 84), (1260, false, 84), (1262, false, 84), (1268, false, 84), (1270, false, 84), (1284, false, 84), (1288, false, 84), (1316, false, 84), (1318, false, 84), (1324, false, 84), (1326, false, 84), (1332, false, 84), (1334, false, 84)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf21 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse10)
    (cert := [(0, true, 26), (2, true, 89), (3, true, 261), (4, true, 67), (6, true, 61), (7, true, 62), (9, true, 2), (10, true, 62), (12, true, 7), (14, true, 22), (17, true, 2), (18, true, 60), (20, true, 26), (23, true, 58), (24, true, 4), (25, true, 20), (29, true, 20), (30, true, 27), (31, true, 20), (33, true, 21), (36, true, 356), (38, true, 1007), (39, true, 62), (41, true, 26), (43, true, 92), (44, true, 173), (45, true, 62), (46, true, 107), (47, true, 62), (49, true, 124), (50, true, 20), (51, true, 27), (52, true, 20), (53, true, 21), (55, true, 89), (56, true, 62), (57, true, 62), (59, true, 124), (60, true, 62), (62, true, 26), (65, true, 87), (66, true, 179), (69, true, 62), (70, true, 124), (71, true, 20), (73, true, 124), (75, true, 186), (76, true, 20), (77, true, 89), (78, true, 20), (80, true, 21), (82, true, 62), (86, true, 31), (87, true, 82), (88, true, 83), (89, true, 60), (90, true, 20), (91, true, 6), (92, true, 1), (94, true, 1), (96, true, 1), (98, true, 1), (99, true, 1), (104, true, 1), (106, true, 1), (108, true, 1), (110, true, 1), (111, true, 1), (112, true, 89), (113, false, 62), (114, false, 356), (115, false, 92), (116, false, 62), (118, false, 127), (119, true, 173), (120, true, 204), (121, false, 1007), (122, false, 124)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1220, false, 1), (1224, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1288, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1320, false, 1), (1324, false, 1), (1326, false, 1), (1332, false, 1), (1334, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse10_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
