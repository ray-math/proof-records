import ProofLab.Erdos1011N41S8L5R63J37T3Sparse19

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf38 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse19)
    (cert := [(0, true, 66), (1, true, 143), (2, true, 36), (3, true, 91), (4, true, 46), (5, true, 71), (7, true, 91), (9, true, 10), (10, true, 35), (12, true, 23), (13, true, 5), (14, true, 23), (16, true, 23), (17, true, 10), (19, true, 46), (20, true, 182), (21, true, 51), (22, true, 45), (25, true, 81), (28, true, 25), (29, true, 15), (30, true, 219), (31, true, 23), (32, true, 56), (33, true, 5), (34, true, 23), (35, true, 10), (36, true, 172), (37, true, 106), (38, true, 455), (40, true, 10), (42, true, 51), (43, true, 10), (44, true, 20), (45, true, 10), (46, true, 5), (47, true, 25), (48, true, 5), (49, true, 71), (50, true, 58), (51, true, 11), (52, true, 61), (54, true, 57), (55, true, 12), (56, true, 10), (57, true, 46), (58, true, 69), (60, true, 46), (61, true, 10), (62, true, 56), (63, true, 10), (64, true, 51), (66, true, 107), (67, true, 10), (69, true, 43), (70, true, 10), (71, true, 15), (72, true, 25), (73, true, 38), (74, true, 23), (75, true, 81), (76, true, 76), (77, true, 46), (80, true, 10), (81, true, 5), (82, true, 10), (83, true, 5), (84, true, 15), (85, true, 25), (86, true, 15), (87, true, 5), (88, true, 10), (89, true, 10), (90, true, 5), (91, true, 10), (92, true, 20), (93, true, 10), (94, true, 5), (95, true, 25), (96, true, 5), (97, true, 15), (98, true, 10), (99, true, 10), (100, true, 10), (101, true, 10), (102, true, 5), (103, true, 15), (104, true, 10), (105, true, 20), (106, true, 10), (107, true, 15), (108, true, 25), (109, true, 15), (110, true, 10), (111, true, 10), (112, true, 10), (113, true, 5), (114, true, 10), (115, true, 71), (117, false, 219), (118, false, 106), (119, true, 228), (120, false, 455), (121, false, 45), (122, false, 96), (123, true, 149), (124, true, 56)])
    (bcert := [(1188, false, 10), (1189, false, 10), (1190, false, 10), (1192, false, 10), (1196, false, 10), (1197, false, 10), (1198, false, 10), (1204, false, 10), (1220, false, 10), (1222, false, 10), (1224, false, 5), (1228, false, 10), (1230, false, 10), (1252, false, 10), (1253, false, 10), (1254, false, 10), (1256, false, 10), (1260, false, 10), (1262, false, 10), (1268, false, 10), (1270, false, 10), (1284, false, 10), (1288, false, 5), (1316, false, 10), (1332, false, 10)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf39 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse19)
    (cert := [(0, true, 14), (1, true, 4), (3, true, 17), (5, true, 13), (6, true, 10), (8, true, 3), (9, true, 3), (10, true, 2), (11, true, 2), (12, true, 5), (14, true, 5), (15, true, 7), (16, true, 5), (18, true, 4), (19, true, 13), (20, true, 13), (21, true, 10), (23, true, 7), (24, true, 4), (26, true, 13), (27, true, 12), (28, true, 4), (30, true, 69), (31, true, 5), (33, true, 3), (34, true, 5), (35, true, 4), (36, true, 5), (37, true, 6), (38, true, 63), (39, true, 3), (40, true, 4), (41, true, 13), (43, true, 4), (44, true, 7), (45, true, 4), (47, true, 4), (49, true, 19), (50, true, 5), (51, true, 10), (52, true, 13), (53, true, 5), (56, true, 7), (57, true, 10), (59, true, 15), (60, true, 10), (62, true, 13), (63, true, 4), (64, true, 10), (65, true, 23), (67, true, 4), (68, true, 12), (70, true, 4), (72, true, 4), (73, true, 5), (74, true, 5), (75, true, 14), (76, true, 17), (77, true, 10), (78, true, 4), (79, true, 3), (115, true, 19), (116, false, 3), (117, false, 69), (118, false, 6), (119, true, 26), (120, false, 63), (121, false, 4), (122, true, 25), (123, false, 20)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse19_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
