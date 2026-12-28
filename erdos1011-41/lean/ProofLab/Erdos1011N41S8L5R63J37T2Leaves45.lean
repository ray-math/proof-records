import ProofLab.Erdos1011N41S8L5R63J37T2Sparse45

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf90 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse45)
    (cert := [(0, true, 2), (1, true, 4), (2, true, 4), (3, true, 3), (6, true, 1), (7, true, 2), (9, true, 7), (10, true, 9), (11, true, 8), (12, true, 5), (16, true, 2), (18, true, 2), (20, true, 4), (21, true, 3), (22, true, 1), (23, true, 7), (24, true, 2), (25, true, 2), (26, true, 6), (33, true, 1), (36, true, 6), (37, true, 3), (39, true, 2), (40, true, 1), (41, true, 1), (42, true, 1), (43, true, 2), (45, true, 1), (46, true, 1), (47, true, 2), (49, true, 2), (52, true, 7), (53, true, 10), (54, true, 2), (56, true, 7), (57, true, 24), (58, false, 6)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1220, false, 2), (1222, false, 1), (1224, false, 2), (1228, false, 1), (1230, false, 1), (1236, false, 2), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1284, false, 2), (1286, false, 1), (1288, false, 2), (1292, false, 1), (1294, false, 1), (1300, false, 2), (1316, false, 2), (1317, false, 2), (1318, false, 2), (1320, false, 2), (1324, false, 2), (1325, false, 2), (1326, false, 2), (1332, false, 2), (1348, false, 2), (1350, false, 1), (1352, false, 2), (1356, false, 1), (1358, false, 1), (1364, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf91 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(205, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse45)
    (cert := [(0, true, 10), (1, true, 10), (2, true, 10), (4, true, 4), (5, true, 2), (6, true, 2), (7, true, 4), (8, true, 2), (9, true, 10), (10, true, 4), (13, true, 10), (14, true, 8), (15, true, 18), (16, true, 10), (17, true, 10), (18, true, 14), (19, true, 2), (20, true, 10), (21, true, 14), (24, true, 6), (25, true, 10), (26, true, 14), (27, true, 2), (28, true, 6), (29, true, 6), (30, true, 2), (31, true, 2), (32, true, 8), (34, true, 2), (35, true, 1), (36, true, 10), (37, true, 10), (38, true, 6), (39, true, 4), (43, true, 4), (44, true, 4), (45, true, 4), (49, true, 10), (51, true, 10), (53, true, 24), (54, true, 14), (56, true, 24), (57, true, 14), (58, true, 36)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1193, false, 4), (1196, false, 4), (1197, false, 4), (1204, false, 4), (1220, false, 4), (1221, false, 4), (1222, false, 4), (1224, false, 4), (1225, false, 4), (1228, false, 4), (1229, false, 4), (1236, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1300, false, 4), (1316, false, 4), (1318, false, 4), (1320, false, 4), (1332, false, 4), (1348, false, 4), (1350, false, 4), (1352, false, 4), (1364, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse45_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
