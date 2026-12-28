import ProofLab.Erdos1011N41S8L5R63J37T3Sparse43

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf86 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse43)
    (cert := [(0, true, 18), (1, true, 24), (2, true, 14), (3, true, 24), (4, true, 16), (5, true, 2), (6, true, 24), (7, true, 6), (9, true, 12), (11, true, 18), (12, true, 4), (13, true, 2), (17, true, 22), (20, true, 20), (21, true, 18), (22, true, 40), (23, true, 2), (24, true, 146), (26, true, 20), (27, true, 18), (30, true, 20), (32, true, 288), (34, true, 18), (35, true, 2), (36, true, 18), (38, true, 36), (39, true, 2), (41, true, 4), (42, true, 2), (44, true, 2), (45, true, 164), (46, true, 144), (48, true, 18), (49, true, 18), (50, true, 40), (51, true, 10), (52, true, 8), (54, true, 18), (58, true, 20), (61, true, 40), (62, true, 2), (64, true, 38), (66, true, 58), (67, true, 2), (69, true, 22), (70, true, 2), (72, true, 2), (74, true, 2), (76, true, 20), (78, true, 9), (79, true, 20), (80, true, 4), (81, true, 18), (82, true, 2), (83, true, 4), (85, true, 2), (86, true, 4), (87, true, 2), (89, true, 2), (90, true, 2), (91, true, 4), (92, true, 2), (93, true, 2), (94, true, 4), (98, true, 2), (99, true, 4), (100, true, 2), (101, true, 2), (102, true, 4), (103, true, 2), (104, true, 4), (105, true, 2), (106, true, 2), (107, true, 2), (108, true, 2), (112, true, 2), (113, true, 2), (114, true, 2), (115, true, 164), (116, false, 162), (117, true, 146), (118, true, 20), (121, false, 288), (122, true, 20)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1222, false, 2), (1228, false, 2), (1230, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1262, false, 2), (1268, false, 2), (1272, false, 2), (1284, false, 2), (1288, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 2), (1318, false, 2), (1324, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse43_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf87 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1188, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1196, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse43)
    (cert := [(0, true, 19), (1, true, 12), (3, true, 23), (6, true, 10), (7, true, 6), (8, true, 7), (10, true, 3), (12, true, 4), (13, true, 6), (14, true, 6), (15, true, 1), (16, true, 3), (18, true, 14), (19, true, 3), (22, true, 6), (24, true, 63), (25, true, 3), (26, true, 11), (28, true, 3), (29, true, 117), (31, true, 11), (33, true, 17), (37, true, 6), (40, true, 2), (43, true, 13), (45, true, 54), (46, true, 44), (47, true, 2), (48, true, 7), (50, true, 8), (51, true, 9), (53, true, 6), (55, true, 20), (56, true, 17), (57, true, 13), (59, true, 5), (60, true, 3), (63, true, 6), (65, true, 14), (68, true, 5), (71, true, 13), (73, true, 13), (75, true, 16), (77, true, 3), (79, true, 19), (80, true, 23), (81, true, 6), (82, true, 13), (84, true, 11), (88, true, 11), (91, true, 2), (93, true, 13), (94, true, 2), (95, true, 11), (96, true, 11), (97, true, 13), (99, true, 2), (102, true, 2), (104, true, 2), (106, true, 13), (107, true, 13), (108, true, 13), (109, true, 11), (110, true, 11), (111, true, 2), (113, true, 2), (114, true, 2), (115, true, 54), (116, false, 44), (117, true, 63), (118, true, 11), (121, true, 17), (122, false, 24), (123, false, 120)])
    (bcert := [(1188, false, 13), (1189, false, 13), (1190, false, 13), (1192, false, 13), (1193, false, 9), (1197, false, 13), (1198, false, 13), (1204, false, 13), (1206, false, 13), (1220, false, 13), (1221, false, 9), (1222, false, 13), (1224, false, 13), (1225, false, 9), (1228, false, 13), (1229, false, 9), (1230, false, 13), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1288, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse43_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
