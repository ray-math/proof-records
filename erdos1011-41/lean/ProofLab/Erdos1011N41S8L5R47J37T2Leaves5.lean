import ProofLab.Erdos1011N41S8L5R47J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse5)
    (cert := [(0, true, 44), (1, true, 20), (4, true, 2), (6, true, 2), (8, true, 22), (9, true, 18), (10, true, 2), (12, true, 22), (13, true, 22), (15, true, 4), (20, true, 22), (21, true, 44), (22, true, 22), (23, true, 22), (24, true, 22), (25, true, 44), (26, true, 4), (29, true, 44), (31, true, 22), (32, true, 4), (34, true, 4), (36, true, 22), (38, true, 4), (40, true, 2), (41, true, 20), (45, true, 44), (47, true, 4), (48, true, 4), (50, true, 4), (51, true, 8), (52, true, 18), (54, true, 4), (55, true, 16), (57, true, 10), (59, true, 4), (60, true, 7), (61, true, 44), (62, true, 44), (63, true, 22), (64, true, 22), (65, true, 22), (66, true, 22), (69, true, 44), (70, true, 88), (71, true, 88)])
    (bcert := [(1188, false, 22), (1189, false, 22), (1190, false, 22), (1192, false, 22), (1193, false, 22), (1196, false, 22), (1198, false, 22), (1220, false, 22), (1221, false, 22), (1222, false, 22), (1224, false, 22), (1225, false, 22), (1252, false, 22), (1253, false, 22), (1254, false, 22), (1256, false, 22), (1257, false, 22), (1260, false, 22), (1262, false, 22), (1284, false, 22), (1285, false, 22), (1286, false, 22), (1288, false, 22), (1289, false, 22), (1316, false, 22), (1317, false, 22), (1318, false, 22), (1320, false, 22), (1321, false, 22), (1324, false, 22), (1326, false, 22), (1348, false, 22), (1349, false, 22), (1350, false, 22), (1352, false, 22), (1353, false, 22)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse5)
    (cert := [(0, true, 50), (2, true, 16), (3, true, 54), (5, true, 46), (6, true, 54), (7, true, 50), (8, true, 54), (11, true, 4), (14, true, 50), (15, true, 34), (16, true, 50), (17, true, 54), (18, true, 100), (19, true, 50), (26, true, 16), (27, true, 18), (28, true, 236), (30, true, 50), (32, true, 34), (33, true, 34), (35, true, 38), (37, true, 12), (39, true, 34), (41, true, 8), (42, true, 42), (43, true, 50), (44, true, 50), (46, true, 34), (49, true, 34), (50, true, 34), (52, true, 84), (53, true, 34), (55, true, 50), (56, true, 18), (57, true, 16), (58, true, 9), (59, true, 16), (61, true, 50), (62, true, 4), (63, true, 50), (64, true, 4), (65, true, 4), (67, true, 4), (68, true, 204), (69, false, 236), (70, false, 50)])
    (bcert := [(1188, false, 4), (1189, false, 4), (1190, false, 4), (1192, false, 4), (1196, false, 4), (1197, false, 4), (1198, false, 4), (1220, false, 4), (1222, false, 4), (1224, false, 4), (1228, false, 4), (1230, false, 4), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1294, false, 4), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1325, false, 4), (1326, false, 4), (1348, false, 4), (1350, false, 4), (1352, false, 4), (1356, false, 4), (1358, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
