import ProofLab.Erdos1011N41S8L5R61J37T3Sparse2

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf4 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse2)
    (cert := [(0, true, 24), (2, true, 17), (4, true, 8), (5, true, 8), (6, true, 16), (9, true, 2), (13, true, 4), (17, true, 8), (18, true, 8), (19, true, 8), (23, true, 4), (24, true, 4), (25, true, 2), (28, true, 156), (29, true, 36), (32, true, 11), (33, true, 20), (34, true, 13), (35, true, 5), (36, true, 96), (38, true, 4), (40, true, 24), (41, true, 11), (43, true, 11), (44, true, 11), (45, true, 5), (47, true, 9), (48, true, 5), (51, true, 24), (53, true, 11), (54, true, 11), (55, true, 13), (56, true, 19), (57, true, 19), (58, true, 24), (59, true, 15), (60, true, 9), (61, true, 5), (63, true, 24), (64, true, 28), (65, true, 24), (66, true, 48), (67, true, 11), (69, true, 11), (70, true, 11), (71, true, 5), (72, true, 9), (73, true, 5), (75, true, 12), (76, true, 24), (77, true, 24), (78, true, 8), (79, true, 7), (81, true, 2), (82, true, 4), (83, true, 4), (84, true, 4), (85, true, 4), (86, true, 2), (88, true, 11), (89, true, 5), (90, true, 4), (93, true, 11), (94, true, 11), (95, true, 11), (96, true, 5), (97, true, 9), (98, true, 5), (99, true, 11), (100, true, 5), (101, true, 4), (104, true, 11), (105, true, 11), (106, true, 11), (107, true, 5), (108, true, 9), (109, true, 5), (111, true, 7), (112, true, 5), (113, true, 4), (114, true, 7), (118, true, 33), (119, false, 156), (120, false, 36), (121, false, 96), (122, true, 62), (123, false, 4)])
    (bcert := [(1126, false, 7), (1134, false, 7), (1142, false, 7), (1158, false, 7), (1188, false, 7), (1189, false, 7), (1190, false, 7), (1192, false, 7), (1193, false, 7), (1196, false, 7), (1198, false, 7), (1204, false, 7), (1206, false, 7), (1208, false, 2), (1220, false, 7), (1221, false, 7), (1222, false, 3), (1224, false, 7), (1225, false, 7), (1236, false, 2), (1240, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t3_leaf5 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 3 ++ [⟨[(238, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t3_sparse2)
    (cert := [(0, true, 134), (1, true, 44), (2, true, 116), (3, true, 54), (4, true, 110), (7, true, 26), (8, true, 12), (10, true, 12), (11, true, 12), (12, true, 26), (13, true, 6), (14, true, 26), (15, true, 26), (16, true, 26), (17, true, 78), (18, true, 52), (20, true, 116), (21, true, 122), (22, true, 110), (23, true, 6), (24, true, 12), (26, true, 12), (27, true, 12), (28, true, 610), (29, true, 82), (30, true, 26), (31, true, 12), (33, true, 140), (34, true, 116), (36, true, 156), (37, true, 26), (38, true, 26), (39, true, 32), (40, true, 136), (42, true, 12), (44, true, 12), (46, true, 2), (47, true, 10), (48, true, 12), (49, true, 26), (50, true, 26), (51, true, 130), (52, true, 12), (54, true, 104), (56, true, 122), (57, true, 128), (58, true, 134), (59, true, 74), (60, true, 30), (62, true, 26), (63, true, 130), (64, true, 130), (65, true, 136), (66, true, 240), (68, true, 12), (70, true, 12), (72, true, 12), (73, true, 12), (74, true, 13), (75, true, 39), (76, true, 128), (77, true, 96), (78, true, 60), (79, true, 12), (80, true, 12), (81, true, 12), (82, true, 6), (84, true, 6), (85, true, 12), (86, true, 12), (87, true, 12), (88, true, 12), (91, true, 6), (92, true, 6), (94, true, 12), (95, true, 12), (97, true, 12), (98, true, 12), (99, true, 12), (102, true, 6), (103, true, 6), (105, true, 12), (106, true, 12), (108, true, 12), (109, true, 12), (110, true, 12), (112, true, 6), (114, true, 12), (115, true, 6), (116, true, 6), (117, true, 6), (118, true, 256), (119, false, 610), (120, false, 82), (121, false, 156), (122, true, 384), (123, true, 348)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1192, false, 12), (1193, false, 6), (1196, false, 12), (1204, false, 12), (1220, false, 12), (1221, false, 6), (1252, false, 12), (1253, false, 12), (1256, false, 12), (1257, false, 6), (1260, false, 12), (1268, false, 12), (1272, false, 6), (1284, false, 12), (1316, false, 12), (1317, false, 6), (1320, false, 6), (1324, false, 12), (1332, false, 12), (1348, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t3_sparse2_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
