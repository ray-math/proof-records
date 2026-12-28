import ProofLab.Erdos1011N41S8L5R63J37T2Sparse20

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf40 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], some (1 : Int), none⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse20)
    (cert := [(0, true, 13), (1, true, 20), (2, true, 4), (3, true, 11), (4, true, 4), (5, true, 2), (6, true, 3), (8, true, 13), (9, true, 2), (10, true, 2), (12, true, 2), (13, true, 2), (14, true, 2), (16, true, 4), (17, true, 36), (18, true, 2), (19, true, 22), (20, true, 2), (21, true, 2), (22, true, 38), (23, true, 30), (27, true, 4), (28, true, 2), (29, true, 4), (30, true, 44), (31, true, 2), (32, true, 6), (33, true, 4), (34, true, 2), (35, true, 6), (36, true, 2), (37, true, 9), (39, true, 14), (40, true, 14), (41, true, 20), (42, true, 4), (43, true, 6), (44, true, 4), (45, true, 1), (46, true, 2), (47, true, 6), (49, true, 6), (50, true, 13), (52, true, 1), (53, true, 6), (55, true, 3), (56, true, 2), (57, true, 9), (59, true, 9), (60, true, 2), (62, true, 17), (63, true, 14), (64, true, 4), (65, true, 14), (66, true, 4), (67, true, 4), (68, true, 3), (69, true, 1), (72, true, 3), (73, true, 3), (75, true, 5), (76, true, 9), (77, true, 5), (78, true, 5), (79, true, 5), (80, true, 5), (81, true, 4), (83, true, 4), (84, true, 3), (85, true, 42), (86, false, 36), (87, false, 6), (88, false, 22), (89, true, 4), (90, false, 2), (91, true, 36), (92, false, 30), (93, true, 48)])
    (bcert := [(1188, false, 9), (1189, false, 9), (1190, false, 9), (1192, false, 9), (1193, false, 2), (1196, false, 9), (1197, false, 5), (1198, false, 9), (1204, false, 9), (1206, false, 9), (1208, false, 4), (1220, false, 9), (1221, false, 6), (1222, false, 5), (1224, false, 5), (1225, false, 2), (1228, false, 5), (1229, false, 2), (1230, false, 5), (1252, false, 9), (1253, false, 9), (1254, false, 9), (1256, false, 9), (1257, false, 2), (1260, false, 9), (1261, false, 5), (1262, false, 9), (1268, false, 9), (1270, false, 9), (1272, false, 4), (1284, false, 9), (1285, false, 6), (1286, false, 5), (1288, false, 5), (1289, false, 2), (1292, false, 5), (1293, false, 2), (1294, false, 5), (1316, false, 4), (1317, false, 4), (1318, false, 4), (1320, false, 4), (1324, false, 4), (1326, false, 4), (1332, false, 4), (1334, false, 4), (1348, false, 4), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf41 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse20)
    (cert := [(0, true, 10), (1, true, 9), (2, true, 1), (3, true, 9), (4, true, 8), (5, true, 8), (6, true, 1), (7, true, 2), (11, true, 8), (14, true, 8), (15, true, 1), (17, true, 35), (19, true, 94), (20, true, 8), (24, true, 10), (25, true, 9), (26, true, 8), (27, true, 8), (28, true, 8), (31, true, 8), (32, true, 16), (34, true, 8), (35, true, 8), (36, true, 8), (38, true, 17), (39, true, 11), (40, true, 11), (41, true, 11), (43, true, 8), (45, true, 2), (46, true, 8), (47, true, 17), (48, true, 2), (49, true, 16), (51, true, 25), (52, true, 7), (53, true, 2), (54, true, 2), (55, true, 1), (56, true, 1), (58, true, 2), (59, true, 10), (61, true, 4), (62, true, 10), (63, true, 4), (64, true, 8), (65, true, 4), (68, true, 1), (69, true, 2), (70, true, 1), (71, true, 2), (72, true, 1), (73, true, 1), (74, true, 2), (75, true, 2), (76, true, 2), (77, true, 2), (78, true, 2), (79, true, 2), (82, true, 2), (84, true, 1), (85, true, 25), (86, false, 35), (87, false, 16), (88, false, 94), (89, true, 8), (90, false, 9), (92, true, 27)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 1), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1220, false, 2), (1221, false, 1), (1224, false, 2), (1225, false, 1), (1228, false, 2), (1229, false, 1), (1252, false, 2), (1253, false, 2), (1254, false, 2), (1256, false, 2), (1257, false, 1), (1260, false, 2), (1261, false, 2), (1262, false, 2), (1268, false, 2), (1270, false, 2), (1284, false, 2), (1285, false, 1), (1288, false, 2), (1289, false, 1), (1292, false, 2), (1293, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse20_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
