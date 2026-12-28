import ProofLab.Erdos1011N41S8L5R63J37T2Sparse5

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf10 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 50), (1, true, 10), (2, true, 41), (3, true, 9), (4, true, 10), (5, true, 8), (6, true, 22), (9, true, 32), (10, true, 12), (11, true, 4), (12, true, 4), (13, true, 4), (14, true, 22), (15, true, 22), (16, true, 135), (17, true, 113), (20, true, 4), (21, true, 74), (22, true, 4), (24, true, 4), (25, true, 4), (27, true, 8), (29, true, 4), (31, true, 15), (32, true, 29), (33, true, 38), (34, true, 8), (35, true, 14), (36, true, 145), (37, true, 32), (38, true, 8), (39, true, 8), (40, true, 2), (42, true, 8), (43, true, 16), (44, true, 2), (45, true, 18), (47, true, 2), (48, true, 2), (50, true, 18), (51, true, 18), (53, true, 4), (54, true, 40), (55, true, 38), (56, true, 8), (57, true, 42), (58, true, 4), (63, true, 4), (66, true, 14), (68, true, 2), (70, true, 2), (71, true, 14), (72, true, 2), (73, true, 2), (74, true, 18), (75, true, 14), (76, true, 14), (77, true, 14), (78, true, 14), (79, true, 16), (80, true, 3), (81, true, 9), (82, true, 2), (84, false, 12), (85, false, 74), (86, true, 171), (87, false, 8), (88, true, 165), (89, true, 70), (90, false, 113)])
    (bcert := [(1188, false, 28), (1189, false, 28), (1190, false, 28), (1192, false, 28), (1193, false, 26), (1196, false, 28), (1198, false, 28), (1204, false, 28), (1206, false, 14), (1208, false, 28), (1220, false, 28), (1221, false, 16), (1222, false, 12), (1224, false, 14), (1225, false, 14), (1228, false, 12), (1230, false, 12), (1236, false, 26), (1240, false, 14), (1252, false, 28), (1253, false, 28), (1254, false, 28), (1256, false, 28), (1257, false, 26), (1260, false, 28), (1262, false, 28), (1268, false, 28), (1270, false, 28), (1272, false, 14), (1284, false, 28), (1285, false, 16), (1286, false, 12), (1288, false, 14), (1289, false, 14), (1292, false, 12), (1294, false, 12), (1300, false, 12), (1316, false, 14), (1317, false, 14), (1318, false, 14), (1320, false, 14), (1321, false, 12), (1324, false, 14), (1326, false, 14), (1348, false, 14), (1349, false, 2)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf11 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], none, some (0 : Int)⟩, ⟨[(302, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(212, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse5)
    (cert := [(0, true, 13), (1, true, 10), (2, true, 23), (4, true, 20), (5, true, 5), (7, true, 10), (8, true, 3), (11, true, 5), (12, true, 5), (13, true, 5), (14, true, 10), (15, true, 20), (18, true, 20), (19, true, 20), (21, true, 152), (22, true, 5), (23, true, 7), (24, true, 5), (25, true, 5), (26, true, 7), (27, true, 17), (28, true, 10), (30, true, 10), (31, true, 5), (32, true, 15), (33, true, 13), (34, true, 20), (35, true, 13), (36, true, 18), (37, true, 8), (38, true, 10), (39, true, 20), (40, true, 3), (41, true, 5), (42, true, 5), (43, true, 30), (44, true, 3), (45, true, 18), (46, true, 1), (47, true, 2), (49, true, 3), (52, true, 5), (53, true, 5), (54, true, 13), (55, true, 23), (56, true, 10), (57, true, 16), (59, true, 7), (60, true, 7), (61, true, 7), (62, true, 10), (64, true, 10), (65, true, 10), (66, true, 13), (67, true, 10), (68, true, 3), (69, true, 10), (70, true, 3), (71, true, 13), (72, true, 3), (74, true, 3), (76, true, 3), (77, true, 13), (79, true, 3), (83, true, 10), (84, false, 15), (85, false, 152), (86, true, 20), (87, false, 10), (88, true, 11), (89, true, 18), (90, true, 40)])
    (bcert := [(1188, false, 13), (1189, false, 13), (1190, false, 13), (1192, false, 13), (1193, false, 13), (1196, false, 13), (1198, false, 13), (1204, false, 13), (1206, false, 13), (1208, false, 13), (1220, false, 13), (1221, false, 13), (1222, false, 10), (1224, false, 13), (1225, false, 13), (1228, false, 10), (1230, false, 10), (1236, false, 13), (1238, false, 10), (1240, false, 13), (1252, false, 3), (1253, false, 3), (1254, false, 3), (1256, false, 3), (1260, false, 3), (1262, false, 3), (1268, false, 3), (1270, false, 3), (1272, false, 3), (1284, false, 3), (1288, false, 3), (1300, false, 3), (1304, false, 3)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse5_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
