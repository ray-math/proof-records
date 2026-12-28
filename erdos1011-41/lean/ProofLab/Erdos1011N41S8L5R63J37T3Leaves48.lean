import ProofLab.Erdos1011N41S8L5R63J37T3Sparse48

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf96 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse48)
    (cert := [(0, true, 160), (1, true, 134), (3, true, 220), (4, true, 121), (5, true, 194), (7, true, 73), (8, true, 60), (10, true, 13), (11, true, 13), (12, true, 67), (13, true, 53), (14, true, 67), (15, true, 12), (16, true, 67), (17, true, 53), (18, true, 12), (19, true, 187), (20, true, 12), (21, true, 72), (23, true, 12), (24, true, 19), (25, true, 1297), (26, true, 421), (28, true, 208), (30, true, 67), (31, true, 65), (33, true, 91), (34, true, 7), (35, true, 208), (36, true, 5), (37, true, 134), (39, true, 5), (41, true, 9), (42, true, 56), (44, true, 5), (46, true, 19), (47, true, 1429), (48, true, 1283), (50, true, 201), (51, true, 187), (52, true, 134), (53, true, 67), (54, true, 72), (56, true, 134), (58, true, 86), (59, true, 115), (61, true, 141), (62, true, 187), (63, true, 12), (64, true, 67), (65, true, 67), (66, true, 321), (68, true, 12), (69, true, 139), (71, true, 12), (73, true, 19), (74, true, 67), (75, true, 67), (76, true, 160), (77, true, 220), (78, true, 134), (79, true, 5), (81, true, 53), (82, true, 7), (83, true, 7), (84, true, 7), (85, true, 7), (86, true, 14), (87, true, 7), (88, true, 14), (89, true, 7), (90, true, 7), (91, true, 7), (92, true, 14), (93, true, 14), (94, true, 7), (95, true, 7), (96, true, 7), (97, true, 14), (98, true, 7), (99, true, 14), (100, true, 7), (101, true, 7), (102, true, 7), (103, true, 7), (104, true, 1429), (105, false, 1336), (106, true, 1297), (107, true, 208), (110, true, 208), (112, true, 24), (113, false, 488)])
    (bcert := [(1188, false, 7), (1189, false, 7), (1190, false, 7), (1192, false, 7), (1196, false, 7), (1198, false, 7), (1204, false, 7), (1206, false, 7), (1220, false, 7), (1224, false, 7), (1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1257, false, 7), (1260, false, 7), (1262, false, 7), (1268, false, 7), (1272, false, 7), (1284, false, 7), (1285, false, 7), (1288, false, 7), (1289, false, 7), (1300, false, 7), (1304, false, 7), (1316, false, 7), (1320, false, 7), (1348, false, 7), (1352, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf97 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse48)
    (cert := [(0, true, 8), (2, true, 4), (3, true, 8), (4, true, 2), (5, true, 8), (6, true, 1), (7, true, 6), (8, true, 2), (9, true, 2), (12, true, 3), (13, true, 2), (14, true, 3), (15, true, 2), (16, true, 3), (17, true, 2), (19, true, 8), (20, true, 2), (21, true, 4), (22, true, 2), (25, true, 52), (27, true, 6), (28, true, 8), (29, true, 36), (32, true, 4), (33, true, 6), (35, true, 2), (38, true, 6), (40, true, 2), (43, true, 4), (45, true, 2), (47, true, 54), (48, true, 46), (49, true, 7), (50, true, 2), (51, true, 8), (53, true, 9), (55, true, 4), (57, true, 6), (58, true, 5), (59, true, 4), (60, true, 6), (62, true, 8), (64, true, 2), (65, true, 4), (66, true, 14), (67, true, 2), (70, true, 7), (72, true, 2), (74, true, 3), (75, true, 3), (76, true, 8), (77, true, 10), (78, true, 6), (80, true, 2), (81, true, 2), (104, true, 54), (105, false, 48), (106, true, 52), (107, true, 8), (110, true, 2), (112, true, 3), (113, true, 3), (114, false, 39)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse48_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
