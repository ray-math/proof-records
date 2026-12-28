import ProofLab.Erdos1011N41S8L5R63J37T3Sparse65

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf130 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse65)
    (cert := [(0, true, 20), (1, true, 20), (2, true, 10), (3, true, 10), (4, true, 19), (5, true, 15), (6, true, 9), (7, true, 9), (9, true, 1), (10, true, 5), (11, true, 5), (12, true, 10), (13, true, 5), (15, true, 1), (18, true, 1), (20, true, 10), (21, true, 1), (23, true, 1), (25, true, 5), (26, true, 10), (27, true, 128), (28, true, 10), (30, true, 5), (32, true, 56), (33, true, 1), (35, true, 37), (37, true, 10), (38, true, 1), (41, true, 1), (44, true, 96), (45, true, 10), (46, true, 10), (47, true, 5), (48, true, 5), (49, true, 5), (51, true, 81), (54, true, 10), (55, true, 10), (57, true, 15), (58, true, 10), (62, true, 1), (65, true, 10), (67, true, 1), (69, true, 10), (70, true, 1), (73, true, 1), (77, true, 5), (78, true, 11), (79, true, 11), (80, true, 10), (82, true, 1), (83, true, 9), (101, true, 96), (102, true, 20), (103, true, 10), (104, false, 38), (106, true, 56), (107, true, 123), (109, false, 96)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse65_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf131 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse65)
    (cert := [(0, true, 60), (1, true, 122), (2, true, 82), (4, true, 98), (7, true, 94), (8, true, 20), (9, true, 20), (10, true, 2), (11, true, 2), (13, true, 2), (14, true, 1), (16, true, 4), (17, true, 16), (19, true, 55), (22, true, 16), (24, true, 1), (25, true, 2), (26, true, 20), (27, true, 2), (29, true, 94), (31, true, 1), (32, true, 435), (34, true, 4), (35, true, 431), (36, true, 4), (37, true, 51), (39, true, 16), (40, true, 1), (42, true, 40), (43, true, 1), (44, true, 138), (45, true, 59), (46, true, 55), (47, true, 81), (48, true, 81), (50, true, 4), (52, true, 81), (53, true, 508), (56, true, 4), (57, true, 6), (59, true, 4), (60, true, 1), (61, true, 4), (63, true, 4), (64, true, 8), (66, true, 16), (68, true, 57), (71, true, 16), (72, true, 1), (74, true, 40), (75, true, 3), (76, true, 2), (78, true, 44), (79, true, 122), (80, true, 4), (81, true, 1), (84, true, 39), (85, true, 16), (86, true, 55), (87, true, 16), (88, true, 39), (89, true, 16), (90, true, 55), (91, true, 16), (92, true, 39), (93, true, 16), (94, true, 55), (95, true, 16), (96, true, 39), (97, true, 39), (98, true, 16), (99, true, 39), (100, true, 39), (101, true, 138), (102, true, 114), (103, true, 20), (104, false, 447), (106, true, 435), (108, true, 156), (109, true, 583), (110, false, 1), (111, false, 40), (112, false, 96)])
    (bcert := [(1188, false, 39), (1189, false, 39), (1190, false, 39), (1192, false, 39), (1196, false, 39), (1197, false, 39), (1198, false, 23), (1204, false, 39), (1220, false, 39), (1224, false, 39), (1252, false, 39), (1253, false, 39), (1254, false, 39), (1256, false, 39), (1260, false, 39), (1261, false, 39), (1262, false, 23), (1268, false, 39), (1284, false, 39), (1288, false, 39), (1316, false, 39), (1317, false, 39), (1318, false, 39), (1320, false, 39), (1324, false, 39), (1325, false, 39), (1326, false, 23), (1332, false, 39), (1348, false, 39), (1352, false, 39)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse65_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
