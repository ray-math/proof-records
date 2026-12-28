import ProofLab.Erdos1011N41S8L5R61J37T2Sparse4

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf8 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse4)
    (cert := [(0, true, 43), (1, true, 4), (2, true, 35), (3, true, 30), (4, true, 30), (5, true, 39), (8, true, 30), (10, true, 17), (11, true, 13), (12, true, 12), (17, true, 34), (18, true, 30), (19, true, 22), (20, true, 167), (22, true, 30), (24, true, 30), (27, true, 34), (29, true, 12), (30, true, 4), (35, true, 12), (36, true, 34), (38, true, 13), (41, true, 64), (43, true, 30), (45, true, 4), (46, true, 17), (48, true, 39), (51, true, 12), (52, true, 21), (54, true, 12), (56, true, 18), (58, true, 6), (59, true, 18), (60, true, 13), (61, true, 13), (62, true, 13), (64, true, 9), (68, true, 12), (69, true, 3), (70, true, 43), (71, true, 43), (72, true, 30), (73, true, 22), (76, true, 4), (80, true, 4), (81, true, 13), (82, true, 4), (84, true, 9), (85, true, 13), (86, true, 13), (87, true, 13), (89, true, 9), (92, true, 9), (93, true, 13), (95, true, 9), (96, true, 4), (98, true, 30), (99, true, 22), (100, false, 167), (101, true, 34), (102, true, 34)])
    (bcert := [(1126, false, 22), (1134, false, 22), (1142, false, 22), (1158, false, 22), (1166, false, 18), (1174, false, 13), (1188, false, 13), (1189, false, 13), (1190, false, 13), (1192, false, 13), (1193, false, 13), (1196, false, 13), (1198, false, 13), (1204, false, 13), (1206, false, 13), (1208, false, 13), (1220, false, 13), (1221, false, 13), (1222, false, 4), (1224, false, 13), (1225, false, 13), (1236, false, 13), (1238, false, 4), (1240, false, 13), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 9), (1260, false, 9), (1262, false, 5), (1268, false, 9), (1270, false, 9), (1272, false, 9), (1284, false, 9), (1285, false, 9), (1288, false, 9), (1289, false, 9), (1300, false, 9), (1304, false, 9)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R61J37t2_leaf9 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 61 37 2 ++ [⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(236, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R61J37t2_sparse4)
    (cert := [(0, true, 34), (1, true, 18), (2, true, 22), (3, true, 24), (4, true, 18), (6, true, 12), (7, true, 30), (9, true, 12), (11, true, 18), (12, true, 18), (13, true, 6), (14, true, 6), (15, true, 6), (16, true, 132), (18, true, 40), (19, true, 18), (21, true, 10), (22, true, 30), (23, true, 206), (25, true, 30), (26, true, 4), (28, true, 30), (31, true, 10), (32, true, 16), (33, true, 10), (34, true, 30), (37, true, 30), (39, true, 10), (40, true, 40), (42, true, 10), (44, true, 30), (47, true, 60), (49, true, 10), (50, true, 30), (52, true, 18), (53, true, 12), (54, true, 12), (55, true, 18), (57, true, 60), (63, true, 16), (65, true, 22), (66, true, 16), (67, true, 15), (70, true, 40), (71, true, 34), (72, true, 18), (73, true, 28), (74, true, 6), (75, true, 4), (77, true, 10), (78, true, 16), (79, true, 10), (83, true, 10), (88, true, 16), (89, true, 22), (90, true, 16), (91, true, 6), (92, true, 6), (93, true, 16), (94, true, 16), (97, true, 6), (98, true, 40), (99, true, 18), (100, true, 10), (101, false, 132), (102, false, 206)])
    (bcert := [(1126, false, 22), (1134, false, 22), (1142, false, 22), (1158, false, 22), (1166, false, 22), (1188, false, 22), (1189, false, 22), (1190, false, 16), (1192, false, 22), (1193, false, 16), (1196, false, 22), (1197, false, 22), (1198, false, 16), (1204, false, 22), (1206, false, 16), (1208, false, 6), (1220, false, 22), (1221, false, 22), (1222, false, 16), (1224, false, 16), (1225, false, 16), (1228, false, 22), (1229, false, 22), (1230, false, 16), (1252, false, 12), (1253, false, 12), (1254, false, 6), (1256, false, 12), (1257, false, 6), (1260, false, 12), (1261, false, 12), (1262, false, 6), (1268, false, 12), (1270, false, 6), (1284, false, 12), (1285, false, 12), (1286, false, 6), (1288, false, 6), (1289, false, 6), (1292, false, 12), (1293, false, 12), (1294, false, 6), (1316, false, 6), (1317, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1332, false, 6), (1348, false, 6), (1349, false, 6), (1356, false, 6), (1357, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R61J37t2_sparse4_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
