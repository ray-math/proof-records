import ProofLab.Erdos1011N41S8L5R63J37T3Sparse66

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf132 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse66)
    (cert := [(0, true, 1), (1, true, 3), (2, true, 2), (3, true, 2), (4, true, 2), (6, true, 1), (10, true, 1), (12, true, 1), (14, true, 3), (15, true, 2), (18, true, 8), (20, true, 7), (21, true, 1), (23, true, 2), (24, true, 1), (26, true, 2), (27, true, 4), (29, true, 2), (30, true, 9), (38, true, 1), (40, true, 1), (44, true, 1), (45, true, 3), (47, true, 1), (49, true, 1), (51, true, 1), (53, true, 1), (57, true, 1), (59, true, 1), (60, true, 1), (65, true, 1), (66, true, 1), (67, true, 2), (68, true, 1), (69, true, 1), (70, false, 7), (72, true, 8), (74, true, 6), (75, true, 11), (77, false, 1), (78, true, 3), (79, false, 2)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1196, false, 1), (1197, false, 1), (1198, false, 1), (1204, false, 1), (1220, false, 1), (1224, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1284, false, 1), (1286, false, 1), (1288, false, 1), (1292, false, 1), (1294, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1332, false, 1), (1348, false, 1), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse66_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t3_leaf133 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 3 ++ [⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], some (1 : Int), none⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t3_sparse66)
    (cert := [(0, true, 32), (1, true, 42), (2, true, 32), (3, true, 32), (4, true, 22), (5, true, 12), (7, true, 10), (8, true, 2), (9, true, 8), (10, true, 20), (11, true, 10), (12, true, 22), (13, true, 4), (16, true, 22), (17, true, 26), (18, true, 172), (19, true, 2), (20, true, 152), (21, true, 18), (22, true, 2), (23, true, 42), (24, true, 20), (25, true, 16), (26, true, 42), (27, true, 40), (28, true, 2), (29, true, 34), (30, true, 184), (31, true, 6), (32, true, 10), (33, true, 2), (34, true, 2), (35, true, 6), (36, true, 6), (37, true, 8), (38, true, 20), (39, true, 10), (41, true, 10), (42, true, 2), (43, true, 3), (44, true, 32), (45, true, 54), (46, true, 10), (47, true, 12), (48, true, 8), (49, true, 20), (50, true, 10), (51, true, 10), (52, true, 4), (53, true, 18), (54, true, 2), (55, true, 6), (56, true, 8), (57, true, 20), (58, true, 10), (59, true, 10), (60, true, 10), (61, true, 2), (62, true, 8), (63, true, 2), (64, true, 2), (65, true, 8), (66, true, 12), (67, true, 42), (68, true, 36), (69, true, 22), (70, false, 152), (72, true, 172), (74, true, 72), (75, true, 208), (77, false, 10), (79, true, 48)])
    (bcert := [(1188, false, 12), (1189, false, 12), (1190, false, 12), (1192, false, 12), (1196, false, 12), (1197, false, 2), (1198, false, 12), (1204, false, 12), (1206, false, 2), (1220, false, 12), (1224, false, 12), (1252, false, 12), (1253, false, 12), (1254, false, 12), (1256, false, 12), (1260, false, 12), (1262, false, 8), (1268, false, 12), (1270, false, 10), (1272, false, 2), (1284, false, 12), (1286, false, 10), (1288, false, 12), (1292, false, 2), (1300, false, 2), (1304, false, 2), (1316, false, 12), (1317, false, 12), (1318, false, 2), (1320, false, 12), (1324, false, 2), (1332, false, 10), (1348, false, 12), (1352, false, 12)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t3_sparse66_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
