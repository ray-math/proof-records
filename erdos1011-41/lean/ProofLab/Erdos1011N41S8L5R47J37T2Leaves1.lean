import ProofLab.Erdos1011N41S8L5R47J37T2Sparse1

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf2 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse1)
    (cert := [(0, true, 30), (1, true, 10), (2, true, 10), (3, true, 30), (5, true, 10), (7, true, 10), (12, true, 10), (13, true, 4), (17, true, 30), (21, true, 30), (22, true, 10), (25, true, 4), (30, true, 4), (31, true, 30), (32, true, 10), (34, true, 4), (36, true, 10), (40, true, 20), (43, true, 4), (45, true, 4), (48, true, 4), (49, true, 6), (50, true, 8), (56, true, 4), (57, true, 10), (58, true, 10), (59, true, 10), (60, true, 2), (61, true, 2), (63, true, 4), (64, true, 1), (65, true, 30), (66, true, 30), (67, true, 10), (69, true, 60), (70, true, 20), (71, true, 20), (72, true, 20), (73, true, 20), (74, true, 20), (76, true, 30), (78, false, 4), (79, false, 30), (80, true, 30)])
    (bcert := [(1140, false, 40), (1142, false, 40), (1144, false, 40), (1172, false, 40), (1174, false, 20), (1176, false, 40), (1188, false, 40), (1189, false, 40), (1190, false, 40), (1192, false, 40), (1193, false, 40), (1196, false, 40), (1197, false, 20), (1198, false, 40), (1204, false, 20), (1206, false, 20), (1208, false, 20), (1220, false, 40), (1221, false, 40), (1222, false, 20), (1224, false, 40), (1225, false, 40), (1228, false, 20), (1229, false, 20), (1230, false, 20), (1236, false, 20), (1240, false, 20), (1252, false, 40), (1253, false, 40), (1254, false, 40), (1256, false, 40), (1257, false, 40), (1260, false, 40), (1261, false, 20), (1262, false, 40), (1268, false, 20), (1270, false, 20), (1272, false, 20), (1284, false, 40), (1285, false, 40), (1286, false, 20), (1288, false, 40), (1289, false, 40), (1292, false, 20), (1293, false, 20), (1294, false, 20), (1300, false, 20), (1304, false, 20), (1316, false, 20), (1317, false, 20), (1318, false, 20), (1320, false, 20), (1321, false, 20), (1324, false, 20), (1326, false, 20), (1348, false, 20), (1349, false, 20), (1352, false, 20), (1353, false, 20)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf3 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse1)
    (cert := [(0, true, 21), (3, true, 18), (4, true, 6), (5, true, 18), (6, true, 14), (7, true, 18), (8, true, 4), (9, true, 3), (10, true, 3), (11, true, 1), (12, true, 21), (13, true, 4), (14, true, 18), (15, true, 3), (16, true, 3), (18, true, 18), (19, true, 194), (20, true, 3), (21, true, 16), (23, true, 21), (24, true, 1), (26, true, 22), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 22), (32, true, 21), (33, true, 1), (35, true, 22), (36, true, 18), (37, true, 4), (38, true, 3), (39, true, 20), (41, true, 4), (42, true, 20), (43, true, 22), (44, true, 14), (46, true, 8), (47, true, 22), (51, true, 44), (52, true, 3), (53, true, 3), (54, true, 3), (55, true, 10), (56, true, 12), (60, true, 44), (62, true, 11), (65, true, 21), (66, true, 15), (67, true, 18), (68, true, 3), (75, false, 3), (76, true, 16), (78, false, 22), (79, true, 18), (80, false, 194)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse1_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
