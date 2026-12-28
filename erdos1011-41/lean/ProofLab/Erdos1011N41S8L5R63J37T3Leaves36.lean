import ProofLab.Erdos1011N41S8L5R63J37T3Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse36)
    (cert := [(0, true, 10), (1, true, 6), (2, true, 14), (3, true, 8), (4, true, 14), (6, true, 2), (8, true, 8), (10, true, 10), (12, true, 2), (13, true, 2), (15, true, 14), (16, true, 10), (19, true, 10), (20, true, 10), (21, true, 20), (22, true, 74), (24, true, 4), (25, true, 10), (27, true, 4), (29, true, 14), (31, true, 202), (33, true, 10), (34, true, 4), (35, true, 10), (37, true, 20), (38, true, 4), (40, true, 4), (41, true, 4), (43, true, 4), (44, true, 74), (45, true, 64), (47, true, 10), (48, true, 10), (49, true, 24), (50, true, 8), (51, true, 2), (52, true, 4), (54, true, 10), (58, true, 14), (60, true, 24), (61, true, 4), (64, true, 24), (66, true, 34), (67, true, 4), (69, true, 14), (70, true, 4), (72, true, 4), (74, true, 4), (76, true, 14), (78, true, 5), (79, true, 4), (80, true, 10), (81, true, 10), (82, true, 4), (83, true, 14), (84, true, 4), (86, true, 4), (87, true, 4), (88, true, 4), (89, true, 4), (90, true, 4), (91, true, 4), (92, true, 4), (93, true, 4), (97, true, 4), (98, true, 4), (99, true, 4), (100, true, 4), (101, true, 4), (102, true, 4), (103, true, 4), (104, true, 4), (105, true, 4), (106, true, 4), (107, true, 4), (108, true, 4), (111, true, 4), (114, true, 74), (115, false, 78), (116, true, 74), (117, true, 4), (118, false, 18), (119, false, 202), (120, true, 14)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1204, false, 4), (1206, false, 4), (1208, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1228, false, 4), (1229, false, 4), (1230, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse36_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse36)
    (cert := [(0, true, 43), (1, true, 2), (2, true, 51), (4, true, 22), (5, true, 7), (6, true, 14), (7, true, 15), (9, true, 7), (11, true, 8), (12, true, 14), (13, true, 14), (14, true, 1), (15, true, 45), (17, true, 7), (18, true, 7), (21, true, 14), (22, true, 124), (23, true, 7), (24, true, 25), (26, true, 7), (28, true, 263), (30, true, 25), (32, true, 39), (36, true, 14), (39, true, 4), (42, true, 29), (44, true, 103), (45, true, 81), (46, true, 6), (47, true, 15), (49, true, 18), (50, true, 21), (53, true, 14), (55, true, 46), (56, true, 39), (57, true, 29), (59, true, 18), (62, true, 7), (63, true, 7), (65, true, 32), (68, true, 11), (71, true, 29), (73, true, 29), (75, true, 36), (77, true, 7), (79, true, 43), (80, true, 51), (81, true, 14), (82, true, 29), (83, true, 38), (85, true, 25), (88, true, 4), (90, true, 29), (92, true, 4), (94, true, 25), (95, true, 25), (96, true, 29), (98, true, 4), (101, true, 4), (103, true, 4), (105, true, 29), (106, true, 29), (107, true, 29), (108, true, 25), (109, true, 25), (110, true, 4), (112, true, 4), (113, true, 4), (114, true, 103), (115, false, 81), (116, true, 124), (117, true, 25), (118, false, 67), (119, true, 39), (120, false, 270)])
    (bcert := [(1188, false, 29), (1189, false, 29), (1192, false, 29), (1193, false, 21), (1196, false, 29), (1197, false, 29), (1198, false, 29), (1204, false, 29), (1206, false, 29), (1220, false, 29), (1221, false, 21), (1222, false, 29), (1224, false, 29), (1225, false, 21), (1228, false, 29), (1229, false, 21), (1230, false, 29), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1288, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1324, false, 4), (1325, false, 4), (1326, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse36_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
