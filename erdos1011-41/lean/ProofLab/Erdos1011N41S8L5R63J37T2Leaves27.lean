import ProofLab.Erdos1011N41S8L5R63J37T2Sparse27

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf54 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse27)
    (cert := [(0, true, 2), (1, true, 8), (2, true, 8), (3, true, 2), (4, true, 2), (5, true, 2), (6, true, 2), (7, true, 2), (9, true, 2), (10, true, 2), (11, true, 2), (12, true, 28), (14, true, 44), (16, true, 4), (17, true, 2), (18, true, 2), (19, true, 2), (20, true, 2), (21, true, 6), (22, true, 30), (23, true, 8), (24, true, 2), (25, true, 8), (26, true, 8), (27, true, 8), (28, true, 2), (29, true, 10), (30, true, 36), (32, true, 2), (34, true, 2), (35, true, 6), (37, true, 8), (39, true, 12), (40, true, 4), (41, true, 4), (42, true, 4), (45, true, 6), (46, true, 1), (48, true, 6), (49, true, 2), (50, true, 2), (51, true, 10), (52, true, 2), (53, true, 2), (54, true, 6), (56, true, 2), (57, true, 4), (58, true, 6), (59, true, 2), (60, true, 4), (61, true, 4), (62, true, 4), (63, true, 4), (64, true, 6), (66, true, 4), (67, true, 2), (68, true, 34), (69, false, 44), (70, false, 4), (72, true, 2), (73, true, 38), (74, true, 22), (75, true, 2), (76, false, 28)])
    (bcert := [(1188, false, 6), (1189, false, 6), (1190, false, 6), (1192, false, 6), (1196, false, 6), (1197, false, 6), (1198, false, 6), (1204, false, 6), (1206, false, 6), (1208, false, 6), (1220, false, 6), (1221, false, 4), (1222, false, 6), (1224, false, 2), (1228, false, 6), (1229, false, 4), (1230, false, 6), (1236, false, 2), (1238, false, 2), (1240, false, 2), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1272, false, 4), (1284, false, 4), (1285, false, 2), (1286, false, 4), (1292, false, 4), (1293, false, 2), (1294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf55 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], some (1 : Int), none⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(268, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse27)
    (cert := [(0, true, 14), (1, true, 26), (2, true, 18), (5, true, 6), (6, true, 6), (8, true, 8), (13, true, 14), (14, true, 30), (15, true, 6), (17, true, 14), (19, true, 14), (21, true, 6), (22, true, 14), (23, true, 26), (25, true, 26), (26, true, 26), (27, true, 26), (29, true, 12), (30, true, 26), (31, true, 2), (32, true, 4), (33, true, 2), (35, true, 6), (36, true, 6), (38, true, 6), (39, true, 12), (43, true, 4), (44, true, 4), (47, true, 3), (48, true, 12), (49, true, 12), (50, true, 6), (51, true, 22), (54, true, 6), (55, true, 2), (58, true, 6), (62, true, 8), (63, true, 8), (64, true, 8), (65, true, 8), (66, true, 6), (67, true, 6), (68, true, 20), (69, false, 30), (70, false, 6), (71, true, 6), (72, true, 14), (73, true, 40), (74, true, 72), (75, true, 14), (76, true, 14)])
    (bcert := [(1188, false, 14), (1189, false, 14), (1190, false, 14), (1192, false, 14), (1193, false, 2), (1196, false, 14), (1197, false, 14), (1198, false, 14), (1204, false, 14), (1206, false, 14), (1208, false, 6), (1220, false, 14), (1221, false, 8), (1222, false, 14), (1224, false, 8), (1225, false, 2), (1228, false, 14), (1229, false, 8), (1230, false, 14), (1236, false, 8), (1238, false, 8), (1252, false, 14), (1253, false, 14), (1254, false, 14), (1256, false, 14), (1257, false, 2), (1260, false, 14), (1261, false, 14), (1262, false, 14), (1268, false, 14), (1270, false, 14), (1272, false, 6), (1284, false, 14), (1285, false, 8), (1286, false, 14), (1288, false, 8), (1289, false, 2), (1292, false, 14), (1293, false, 8), (1294, false, 14), (1300, false, 8), (1302, false, 8), (1316, false, 6), (1317, false, 6), (1318, false, 6), (1320, false, 6), (1324, false, 6), (1325, false, 6), (1326, false, 6), (1332, false, 6), (1334, false, 6), (1348, false, 6), (1350, false, 6), (1356, false, 6), (1358, false, 6)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse27_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
