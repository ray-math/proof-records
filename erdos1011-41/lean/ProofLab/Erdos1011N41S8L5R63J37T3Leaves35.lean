import ProofLab.Erdos1011N41S8L5R63J37T3Sparse35

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf70 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse35)
    (cert := [(0, true, 2), (1, true, 3), (2, true, 10), (3, true, 10), (4, true, 10), (8, true, 5), (14, true, 2), (15, true, 5), (16, true, 2), (17, true, 2), (18, true, 5), (19, true, 5), (21, true, 10), (22, true, 5), (23, true, 10), (24, true, 4), (25, true, 10), (26, true, 35), (27, true, 2), (28, true, 82), (29, true, 5), (30, true, 2), (32, true, 2), (35, true, 5), (36, true, 5), (38, true, 15), (44, true, 35), (45, true, 25), (46, true, 4), (47, true, 8), (49, true, 5), (51, true, 15), (52, true, 4), (53, true, 8), (54, true, 4), (58, true, 4), (59, true, 8), (60, true, 4), (63, true, 5), (64, true, 15), (66, true, 15), (68, true, 25), (70, true, 7), (74, true, 7), (77, true, 2), (78, true, 2), (79, true, 1), (80, true, 10), (81, true, 10), (82, true, 10), (106, true, 35), (107, false, 30), (108, true, 35), (109, false, 82), (110, true, 24)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf71 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1190, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse35)
    (cert := [(0, true, 11), (2, true, 15), (4, true, 7), (5, true, 8), (6, true, 9), (7, true, 3), (9, true, 3), (10, true, 3), (11, true, 3), (12, true, 3), (13, true, 3), (14, true, 15), (15, true, 3), (16, true, 3), (17, true, 3), (18, true, 3), (20, true, 3), (21, true, 9), (26, true, 28), (27, true, 3), (29, true, 3), (30, true, 3), (31, true, 43), (33, true, 6), (34, true, 127), (35, true, 5), (37, true, 3), (39, true, 11), (40, true, 4), (41, true, 4), (42, true, 6), (43, true, 6), (44, true, 36), (45, true, 23), (47, true, 9), (48, true, 3), (50, true, 11), (52, true, 9), (55, true, 1), (56, true, 3), (57, true, 2), (59, true, 9), (61, true, 6), (62, true, 8), (63, true, 3), (65, true, 13), (67, true, 11), (69, true, 19), (71, true, 10), (72, true, 6), (73, true, 6), (75, true, 14), (76, true, 3), (80, true, 6), (81, true, 13), (82, true, 3), (83, true, 8), (84, true, 12), (85, true, 6), (86, true, 2), (87, true, 2), (88, true, 4), (89, true, 4), (90, true, 6), (91, true, 6), (92, true, 2), (93, true, 8), (94, true, 4), (95, true, 2), (96, true, 4), (97, true, 4), (98, true, 6), (99, true, 6), (100, true, 8), (101, true, 6), (102, true, 6), (103, true, 2), (104, true, 2), (105, true, 2), (106, true, 36), (107, false, 26), (108, true, 28), (110, false, 20), (111, false, 127), (112, false, 46)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1192, false, 8), (1193, false, 4), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1206, false, 8), (1220, false, 8), (1221, false, 2), (1222, false, 8), (1224, false, 6), (1225, false, 2), (1228, false, 8), (1229, false, 2), (1230, false, 8), (1236, false, 2), (1238, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse35_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
