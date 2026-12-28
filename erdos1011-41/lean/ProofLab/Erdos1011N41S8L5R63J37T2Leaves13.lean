import ProofLab.Erdos1011N41S8L5R63J37T2Sparse13

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf26 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse13)
    (cert := [(0, true, 6), (1, true, 2), (2, true, 2), (3, true, 1), (5, true, 4), (6, true, 2), (8, true, 2), (9, true, 1), (10, true, 1), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 1), (15, true, 1), (16, true, 1), (17, true, 3), (18, true, 19), (19, true, 2), (20, true, 1), (21, true, 6), (22, true, 4), (23, true, 27), (25, true, 2), (26, true, 1), (27, true, 2), (28, true, 2), (30, true, 1), (31, true, 6), (32, true, 3), (33, true, 3), (34, true, 4), (35, true, 2), (36, true, 2), (37, true, 3), (38, true, 3), (39, true, 4), (41, true, 2), (42, true, 3), (43, true, 1), (44, true, 3), (45, true, 5), (46, true, 2), (47, true, 4), (48, true, 3), (49, true, 1), (50, true, 1), (51, true, 3), (52, true, 1), (53, true, 4), (54, true, 4), (55, true, 2), (56, true, 1), (57, true, 3), (58, true, 1), (59, true, 1), (60, true, 1), (61, true, 1), (62, true, 2), (63, true, 1), (64, true, 1), (65, true, 1), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (72, true, 1), (73, true, 2), (74, true, 1), (75, true, 2), (77, true, 1), (78, true, 1), (79, true, 1), (80, false, 3), (82, true, 6), (83, true, 3), (84, true, 1), (86, true, 10), (87, true, 6), (88, true, 3), (89, false, 2), (90, false, 20), (91, false, 27)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 1), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 1), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1236, false, 1), (1238, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf27 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], some (1 : Int), none⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(292, (1 : Int))], none, some (0 : Int)⟩, ⟨[(232, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], none, some (0 : Int)⟩, ⟨[(201, (1 : Int))], some (1 : Int), none⟩, ⟨[(236, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(276, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse13)
    (cert := [(0, true, 2), (1, true, 1), (4, true, 1), (7, true, 1), (8, true, 1), (17, true, 1), (18, true, 2), (21, true, 1), (24, true, 4), (29, true, 3), (31, true, 1), (33, true, 1), (34, true, 1), (35, true, 1), (37, true, 1), (39, true, 2), (40, true, 4), (47, true, 1), (53, true, 1), (54, true, 1), (57, true, 2), (62, true, 1), (69, true, 1), (75, true, 1), (76, true, 1), (79, true, 1), (82, true, 1), (83, true, 1), (84, true, 6), (86, true, 1), (87, true, 1), (88, true, 2), (90, false, 2), (91, true, 4), (92, false, 3)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 2), (1208, false, 2), (1220, false, 2), (1221, false, 1), (1222, false, 1), (1224, false, 1), (1225, false, 1), (1228, false, 1), (1230, false, 1), (1236, false, 2), (1238, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1286, false, 1), (1292, false, 1), (1294, false, 1), (1300, false, 1), (1316, false, 1), (1317, false, 1), (1320, false, 1), (1321, false, 1), (1332, false, 1), (1336, false, 1), (1348, false, 1), (1364, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse13_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
