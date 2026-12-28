import ProofLab.Erdos1011N41S8L5R47J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse4)
    (cert := [(0, true, 160), (3, true, 134), (4, true, 82), (5, true, 788), (6, true, 78), (7, true, 2), (8, true, 4), (10, true, 26), (11, true, 4), (12, true, 56), (13, true, 22), (14, true, 78), (15, true, 4), (17, true, 792), (18, true, 870), (19, true, 792), (20, true, 710), (24, true, 2), (25, true, 158), (26, true, 48), (27, true, 30), (28, true, 78), (29, true, 4), (30, true, 26), (31, true, 76), (32, true, 2), (33, true, 76), (34, true, 2), (35, true, 78), (37, true, 78), (38, true, 30), (39, true, 156), (40, true, 80), (41, true, 78), (42, true, 78), (44, true, 156), (45, true, 26), (46, true, 30), (48, true, 26), (49, true, 78), (50, true, 52), (51, true, 158), (53, true, 39), (55, true, 156), (56, true, 866), (57, true, 78), (58, true, 2), (59, true, 104), (60, true, 2), (61, true, 2), (62, true, 26), (63, true, 2), (64, true, 26), (65, true, 28), (66, true, 2), (67, true, 26), (68, true, 28), (69, true, 26), (70, true, 52), (71, true, 2), (72, true, 52), (73, true, 26), (74, true, 26), (75, true, 52), (76, true, 2), (77, true, 26), (80, true, 158), (81, true, 2454), (82, false, 26), (83, false, 788)])
    (bcert := [(1140, false, 52), (1142, false, 52), (1144, false, 52), (1172, false, 52), (1176, false, 52), (1188, false, 78), (1189, false, 78), (1190, false, 78), (1192, false, 78), (1193, false, 78), (1196, false, 78), (1198, false, 78), (1204, false, 26), (1206, false, 26), (1208, false, 26), (1220, false, 78), (1221, false, 78), (1222, false, 26), (1224, false, 78), (1225, false, 78), (1236, false, 26), (1240, false, 26), (1252, false, 78), (1253, false, 78), (1254, false, 78), (1256, false, 78), (1257, false, 78), (1260, false, 78), (1262, false, 78), (1268, false, 26), (1270, false, 26), (1272, false, 24), (1284, false, 78), (1285, false, 76), (1286, false, 26), (1288, false, 76), (1289, false, 76), (1300, false, 26), (1304, false, 24), (1316, false, 52), (1317, false, 50), (1318, false, 52), (1320, false, 50), (1321, false, 50), (1324, false, 52), (1326, false, 52), (1348, false, 52), (1349, false, 50), (1352, false, 50), (1353, false, 50)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R47J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 47 37 2 ++ [⟨[(204, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩, ⟨[(214, (1 : Int))], some (1 : Int), none⟩, ⟨[(216, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R47J37t2_sparse4)
    (cert := [(0, true, 8), (1, true, 2), (2, true, 2), (3, true, 10), (5, true, 6), (7, true, 4), (9, true, 2), (11, true, 1), (13, true, 4), (16, true, 1), (18, true, 10), (21, true, 6), (22, true, 6), (23, true, 6), (25, true, 8), (26, true, 4), (33, true, 4), (36, true, 4), (38, true, 1), (39, true, 8), (43, true, 4), (47, true, 1), (50, true, 4), (52, true, 4), (54, true, 2), (55, true, 8), (56, true, 10), (57, true, 4), (59, true, 9), (60, true, 1), (61, true, 1), (62, true, 4), (65, true, 1), (68, true, 1), (70, true, 4), (72, true, 5), (73, true, 4), (75, true, 4), (78, true, 2), (80, true, 8), (81, true, 10), (82, false, 4), (83, true, 18)])
    (bcert := [(1140, false, 4), (1142, false, 4), (1144, false, 4), (1172, false, 4), (1176, false, 4), (1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 5), (1196, false, 5), (1198, false, 5), (1220, false, 5), (1221, false, 5), (1222, false, 1), (1224, false, 5), (1225, false, 5), (1228, false, 1), (1230, false, 1), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 7), (1260, false, 9), (1261, false, 5), (1262, false, 9), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 9), (1285, false, 7), (1286, false, 5), (1288, false, 9), (1289, false, 7), (1292, false, 5), (1293, false, 3), (1294, false, 5), (1300, false, 4), (1304, false, 4), (1316, false, 5), (1317, false, 3), (1318, false, 5), (1320, false, 5), (1321, false, 3), (1324, false, 5), (1326, false, 5), (1348, false, 5), (1349, false, 3), (1350, false, 1), (1352, false, 5), (1353, false, 3), (1356, false, 1), (1358, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R47J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
