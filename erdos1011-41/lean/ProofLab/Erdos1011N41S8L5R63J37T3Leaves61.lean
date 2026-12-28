import ProofLab.Erdos1011N41S8L5R63J37T3Sparse61

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf122 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse61)
    (cert := [(0, true, 47), (1, true, 64), (2, true, 10), (3, true, 53), (4, true, 36), (6, true, 10), (7, true, 6), (8, true, 12), (11, true, 4), (14, true, 10), (16, true, 50), (17, true, 21), (18, true, 36), (20, true, 7), (23, true, 14), (24, true, 50), (25, true, 7), (27, true, 50), (28, true, 4), (31, true, 47), (33, true, 235), (35, true, 7), (37, true, 36), (39, true, 14), (40, true, 7), (42, true, 14), (43, true, 43), (44, true, 53), (45, true, 39), (46, true, 36), (49, true, 36), (50, true, 36), (52, true, 11), (55, true, 47), (57, true, 10), (59, true, 36), (61, true, 7), (63, true, 36), (65, true, 72), (67, true, 7), (69, true, 14), (71, true, 7), (73, true, 14), (77, true, 18), (78, true, 54), (79, true, 57), (80, true, 36), (82, true, 7), (83, true, 4), (84, true, 10), (87, true, 7), (89, true, 14), (90, true, 4), (92, true, 7), (93, true, 7), (94, true, 14), (95, true, 7), (96, true, 14), (97, true, 11), (98, true, 10), (99, true, 7), (100, true, 7), (101, true, 14), (102, true, 7), (103, true, 14), (104, true, 7), (107, true, 4), (109, true, 7), (110, true, 3), (112, true, 7), (113, true, 43), (114, true, 92), (115, true, 7), (116, false, 7), (117, true, 50), (118, false, 235), (119, true, 47), (120, true, 11), (121, true, 71), (122, true, 50)])
    (bcert := [(1188, false, 7), (1189, false, 7), (1190, false, 7), (1192, false, 7), (1193, false, 7), (1196, false, 7), (1198, false, 7), (1204, false, 7), (1208, false, 7), (1220, false, 7), (1221, false, 7), (1224, false, 7), (1225, false, 7), (1236, false, 7), (1240, false, 7), (1252, false, 7), (1253, false, 7), (1254, false, 7), (1256, false, 7), (1260, false, 7), (1262, false, 7), (1268, false, 7), (1270, false, 4), (1284, false, 7), (1288, false, 7), (1316, false, 7), (1320, false, 7), (1348, false, 7), (1352, false, 7)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse61_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf123 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse61)
    (cert := [(0, true, 33), (1, true, 127), (2, true, 9), (3, true, 112), (4, true, 15), (5, true, 595), (6, true, 6), (7, true, 103), (9, true, 16), (10, true, 16), (11, true, 3), (12, true, 14), (13, true, 16), (14, true, 96), (15, true, 3), (18, true, 18), (19, true, 3), (20, true, 9), (21, true, 3), (22, true, 97), (24, true, 602), (25, true, 15), (26, true, 709), (29, true, 6), (30, true, 14), (31, true, 16), (32, true, 604), (34, true, 121), (36, true, 18), (38, true, 6), (41, true, 97), (43, true, 112), (44, true, 106), (45, true, 115), (46, true, 14), (47, true, 20), (48, true, 18), (51, true, 34), (53, true, 9), (54, true, 32), (55, true, 11), (56, true, 23), (57, true, 123), (58, true, 18), (60, true, 3), (62, true, 18), (64, true, 36), (66, true, 3), (68, true, 25), (70, true, 3), (72, true, 97), (74, true, 16), (75, true, 7), (76, true, 2), (78, true, 121), (79, true, 39), (80, true, 18), (81, true, 82), (82, true, 6), (83, true, 3), (85, true, 3), (86, true, 3), (87, true, 9), (88, true, 3), (89, true, 15), (90, true, 6), (91, true, 9), (94, true, 6), (96, true, 15), (97, true, 9), (98, true, 9), (99, true, 3), (100, true, 3), (101, true, 9), (102, true, 3), (103, true, 15), (105, true, 6), (106, true, 3), (107, true, 6), (108, true, 6), (111, true, 6), (113, true, 112), (114, true, 221), (115, true, 15), (117, true, 586), (118, true, 121), (119, false, 725), (120, false, 709)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1196, false, 6), (1198, false, 6), (1204, false, 6), (1220, false, 6), (1224, false, 6), (1252, false, 6), (1253, false, 6), (1254, false, 6), (1256, false, 6), (1257, false, 6), (1260, false, 6), (1262, false, 6), (1268, false, 6), (1272, false, 6), (1284, false, 6), (1285, false, 6), (1288, false, 6), (1289, false, 6), (1300, false, 6), (1304, false, 6), (1316, false, 6), (1318, false, 3), (1320, false, 6), (1324, false, 3), (1326, false, 3), (1348, false, 6), (1352, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse61_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
