import ProofLab.Erdos1011N41S8L5R125J37T2Sparse14

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf28 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse14)
    (cert := [(0, true, 10), (1, true, 16), (2, true, 16), (3, true, 12), (4, true, 28), (5, true, 10), (6, true, 10), (7, true, 12), (10, true, 6), (13, true, 6), (14, true, 4), (15, true, 86), (16, true, 6), (17, true, 68), (18, true, 6), (19, true, 12), (24, true, 6), (25, true, 4), (26, true, 4), (27, true, 6), (28, true, 20), (30, true, 6), (33, true, 6), (35, true, 6), (36, true, 16), (37, true, 6), (38, true, 6), (39, true, 4), (42, true, 6), (47, true, 2), (48, true, 2), (51, true, 3), (52, true, 10), (53, true, 84), (54, true, 6), (56, true, 10), (57, true, 4), (58, true, 4), (59, true, 6), (60, true, 4), (61, true, 4), (63, true, 6), (64, true, 86), (65, false, 68), (66, false, 20), (67, true, 6), (68, true, 28), (69, false, 12)])
    (bcert := [(1126, false, 4), (1134, false, 4), (1142, false, 4), (1158, false, 4), (1166, false, 4), (1190, false, 4), (1198, false, 4), (1206, false, 4), (1222, false, 4), (1230, false, 4), (1252, false, 6), (1253, false, 6), (1256, false, 6), (1260, false, 6), (1261, false, 6), (1268, false, 6), (1272, false, 2), (1284, false, 6), (1288, false, 6), (1292, false, 6), (1300, false, 2), (1304, false, 2), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1332, false, 6), (1336, false, 2), (1348, false, 6), (1352, false, 6), (1356, false, 6), (1364, false, 2), (1368, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf29 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse14)
    (cert := [(0, true, 35), (1, true, 40), (2, true, 40), (3, true, 20), (5, true, 25), (6, true, 19), (8, true, 3), (9, true, 3), (10, true, 8), (11, true, 20), (12, true, 3), (13, true, 8), (14, true, 23), (15, true, 141), (16, true, 8), (17, true, 109), (18, true, 8), (20, true, 32), (21, true, 43), (22, true, 4), (23, true, 4), (25, true, 3), (26, true, 23), (27, true, 12), (28, true, 107), (29, true, 3), (30, true, 15), (31, true, 3), (32, true, 6), (33, true, 9), (34, true, 15), (35, true, 32), (36, true, 43), (37, true, 32), (38, true, 12), (39, true, 3), (40, true, 15), (41, true, 3), (42, true, 15), (43, true, 6), (44, true, 6), (45, true, 15), (46, true, 3), (48, true, 3), (49, true, 15), (50, true, 3), (51, true, 3), (52, true, 15), (53, true, 132), (54, true, 12), (55, true, 15), (56, true, 11), (57, true, 3), (58, true, 3), (59, true, 8), (60, true, 3), (61, true, 3), (62, true, 5), (63, true, 8), (64, true, 141), (65, false, 109), (66, false, 107), (67, true, 12), (68, true, 107), (69, true, 75)])
    (bcert := [(1126, false, 3), (1134, false, 3), (1142, false, 3), (1158, false, 3), (1166, false, 3), (1190, false, 3), (1198, false, 3), (1206, false, 3), (1222, false, 3), (1230, false, 3), (1252, false, 8), (1253, false, 8), (1256, false, 8), (1260, false, 8), (1261, false, 8), (1268, false, 8), (1284, false, 8), (1288, false, 8), (1292, false, 8), (1300, false, 5), (1316, false, 8), (1317, false, 8), (1320, false, 8), (1324, false, 8), (1325, false, 8), (1332, false, 8), (1348, false, 8), (1352, false, 8), (1356, false, 8), (1364, false, 5)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse14_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
