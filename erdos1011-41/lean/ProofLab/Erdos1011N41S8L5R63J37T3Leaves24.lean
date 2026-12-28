import ProofLab.Erdos1011N41S8L5R63J37T3Sparse24

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf48 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse24)
    (cert := [(0, true, 2), (1, true, 2), (2, true, 2), (3, true, 2), (4, true, 2), (5, true, 2), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 2), (14, true, 1), (15, true, 2), (17, true, 1), (19, true, 11), (20, true, 1), (21, true, 2), (22, true, 1), (23, true, 1), (25, true, 2), (26, true, 2), (28, true, 2), (29, true, 1), (30, true, 1), (31, true, 1), (32, true, 2), (33, true, 1), (37, true, 2), (38, true, 2), (39, true, 1), (40, true, 2), (43, true, 2), (44, true, 2), (46, true, 4), (47, true, 1), (50, true, 1), (52, true, 1), (54, true, 2), (55, true, 2), (68, true, 2), (70, false, 11), (72, true, 3), (73, true, 2), (74, true, 2), (78, false, 1), (79, false, 4)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf49 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(1193, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse24)
    (cert := [(0, true, 13), (3, true, 20), (4, true, 11), (5, true, 59), (6, true, 4), (7, true, 4), (8, true, 4), (9, true, 4), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 5), (14, true, 111), (15, true, 12), (16, true, 59), (17, true, 47), (18, true, 7), (19, true, 18), (20, true, 2), (21, true, 4), (22, true, 2), (23, true, 2), (24, true, 1), (26, true, 4), (27, true, 1), (28, true, 12), (29, true, 10), (30, true, 14), (32, true, 4), (34, true, 69), (35, true, 18), (36, true, 4), (38, true, 6), (41, true, 4), (42, true, 8), (43, true, 4), (45, true, 4), (46, true, 8), (47, true, 2), (48, true, 7), (49, true, 7), (51, true, 10), (52, true, 2), (53, true, 12), (54, true, 19), (55, true, 4), (56, true, 8), (57, true, 7), (58, true, 1), (59, true, 1), (60, true, 8), (61, true, 7), (62, true, 7), (63, true, 8), (64, true, 1), (65, true, 7), (66, true, 1), (67, true, 7), (68, true, 12), (70, false, 18), (72, true, 116), (74, true, 4), (75, true, 8), (76, true, 18), (77, false, 8), (78, false, 47), (79, true, 81), (80, false, 59)])
    (bcert := [(1188, false, 8), (1189, false, 8), (1190, false, 8), (1192, false, 8), (1196, false, 8), (1197, false, 8), (1198, false, 8), (1204, false, 8), (1220, false, 8), (1221, false, 7), (1222, false, 1), (1224, false, 7), (1225, false, 7), (1228, false, 1), (1230, false, 1), (1236, false, 1), (1252, false, 8), (1253, false, 8), (1254, false, 8), (1256, false, 8), (1257, false, 1), (1260, false, 8), (1261, false, 8), (1262, false, 8), (1268, false, 8), (1270, false, 8), (1284, false, 8), (1286, false, 8), (1288, false, 7), (1292, false, 8), (1294, false, 8), (1316, false, 8), (1317, false, 8), (1318, false, 8), (1320, false, 1), (1321, false, 1), (1324, false, 8), (1325, false, 8), (1326, false, 8), (1348, false, 1), (1350, false, 1), (1356, false, 1), (1358, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse24_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
