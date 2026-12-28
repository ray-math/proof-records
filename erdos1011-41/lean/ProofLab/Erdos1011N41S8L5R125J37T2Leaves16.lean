import ProofLab.Erdos1011N41S8L5R125J37T2Sparse16

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf32 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse16)
    (cert := [(0, true, 10), (1, true, 14), (2, true, 14), (3, true, 16), (4, true, 63), (5, true, 16), (6, true, 8), (7, true, 4), (8, true, 4), (9, true, 8), (10, true, 4), (11, true, 8), (12, true, 2), (13, true, 129), (14, true, 8), (15, true, 93), (16, true, 8), (17, true, 28), (18, true, 8), (19, true, 2), (20, true, 2), (21, true, 8), (22, true, 16), (23, true, 4), (25, true, 12), (26, true, 18), (27, true, 4), (28, true, 8), (29, true, 2), (30, true, 8), (31, true, 2), (32, true, 2), (33, true, 4), (35, true, 12), (36, true, 17), (41, true, 1), (42, true, 7), (43, true, 6), (44, true, 2), (45, true, 2), (46, true, 4), (47, true, 2), (48, true, 2), (50, true, 4), (52, true, 10), (53, true, 111), (54, true, 8), (55, true, 12), (56, true, 2), (57, true, 2), (58, true, 2), (59, true, 2), (60, true, 2), (61, true, 2), (62, true, 10), (63, true, 2), (65, true, 2), (67, true, 8), (68, true, 129), (69, false, 93), (70, true, 16), (71, false, 28), (72, true, 8), (73, true, 14), (74, false, 17)])
    (bcert := [(1126, false, 2), (1134, false, 2), (1142, false, 2), (1158, false, 2), (1166, false, 2), (1190, false, 2), (1198, false, 2), (1206, false, 2), (1222, false, 2), (1230, false, 2), (1252, false, 10), (1253, false, 10), (1256, false, 10), (1257, false, 10), (1260, false, 10), (1268, false, 10), (1272, false, 10), (1284, false, 10), (1285, false, 10), (1288, false, 10), (1289, false, 10), (1292, false, 8), (1300, false, 10), (1304, false, 10), (1316, false, 10), (1320, false, 8), (1324, false, 10), (1332, false, 10), (1336, false, 8), (1348, false, 8), (1352, false, 8), (1356, false, 8), (1364, false, 8), (1368, false, 8)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R125J37t2_leaf33 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 125 37 2 ++ [⟨[(196, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(300, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R125J37t2_sparse16)
    (cert := [(0, true, 16), (1, true, 25), (2, true, 25), (3, true, 20), (5, true, 20), (7, true, 1), (8, true, 1), (9, true, 10), (10, true, 1), (11, true, 10), (12, true, 6), (13, true, 78), (14, true, 10), (15, true, 48), (16, true, 10), (17, true, 20), (18, true, 10), (19, true, 6), (20, true, 6), (21, true, 10), (22, true, 10), (23, true, 1), (24, true, 11), (26, true, 10), (27, true, 9), (28, true, 2), (30, true, 10), (32, true, 6), (33, true, 1), (34, true, 11), (37, true, 46), (38, true, 25), (39, true, 25), (40, true, 2), (43, true, 2), (46, true, 1), (48, true, 4), (49, true, 2), (50, true, 1), (51, true, 4), (52, true, 16), (53, true, 74), (54, true, 10), (55, true, 16), (58, true, 6), (61, true, 6), (62, true, 10), (63, true, 6), (64, true, 6), (66, true, 10), (68, true, 78), (69, false, 48), (70, true, 10), (71, false, 20), (72, true, 10), (73, true, 9), (74, true, 96)])
    (bcert := [(1126, false, 6), (1134, false, 6), (1142, false, 6), (1158, false, 6), (1166, false, 6), (1190, false, 6), (1198, false, 6), (1206, false, 6), (1222, false, 6), (1230, false, 6), (1252, false, 10), (1253, false, 10), (1256, false, 10), (1260, false, 10), (1261, false, 10), (1268, false, 10), (1272, false, 4), (1284, false, 10), (1288, false, 10), (1292, false, 10), (1300, false, 4), (1304, false, 4), (1316, false, 10), (1317, false, 10), (1320, false, 10), (1324, false, 10), (1325, false, 10), (1332, false, 10), (1336, false, 4), (1348, false, 10), (1352, false, 10), (1356, false, 10), (1364, false, 4), (1368, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R125J37t2_sparse16_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
