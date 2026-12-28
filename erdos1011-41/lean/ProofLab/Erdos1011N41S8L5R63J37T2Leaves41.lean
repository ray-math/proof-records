import ProofLab.Erdos1011N41S8L5R63J37T2Sparse41

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf82 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(246, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse41)
    (cert := [(0, true, 17), (1, true, 10), (2, true, 15), (5, true, 12), (6, true, 10), (7, true, 5), (9, true, 5), (14, true, 10), (16, true, 20), (18, true, 11), (19, true, 63), (20, true, 15), (22, true, 15), (23, true, 10), (24, true, 10), (26, true, 53), (30, true, 10), (31, true, 10), (33, true, 15), (37, true, 1), (39, true, 15), (40, true, 15), (41, true, 73), (44, true, 10), (47, true, 10), (49, true, 20), (51, true, 2), (53, true, 2), (55, true, 2), (56, true, 2), (58, true, 2), (59, true, 2), (61, true, 5), (62, true, 19), (63, true, 18), (64, true, 10), (65, true, 7), (66, true, 1), (68, true, 2), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 2), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 3), (78, true, 4), (79, true, 1), (80, true, 2), (81, true, 5), (83, true, 20), (85, false, 53), (86, true, 93), (87, true, 89), (88, true, 15), (89, true, 10)])
    (bcert := [(1188, false, 5), (1189, false, 5), (1190, false, 5), (1192, false, 5), (1193, false, 2), (1196, false, 5), (1197, false, 1), (1198, false, 5), (1204, false, 5), (1206, false, 5), (1208, false, 2), (1220, false, 5), (1221, false, 4), (1222, false, 5), (1224, false, 3), (1225, false, 2), (1252, false, 5), (1253, false, 5), (1254, false, 5), (1256, false, 5), (1257, false, 2), (1260, false, 5), (1261, false, 1), (1262, false, 5), (1268, false, 5), (1270, false, 5), (1272, false, 2), (1284, false, 5), (1285, false, 4), (1286, false, 5), (1288, false, 3), (1289, false, 2), (1316, false, 3), (1317, false, 3), (1318, false, 3), (1320, false, 3), (1324, false, 3), (1326, false, 3), (1332, false, 3), (1334, false, 3), (1348, false, 3), (1349, false, 2), (1350, false, 3), (1352, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf83 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], none, some (0 : Int)⟩, ⟨[(294, (1 : Int))], some (1 : Int), none⟩, ⟨[(200, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse41)
    (cert := [(0, true, 5), (2, true, 5), (3, true, 27), (4, true, 4), (5, true, 4), (6, true, 4), (8, true, 1), (10, true, 2), (11, true, 2), (12, true, 2), (13, true, 23), (15, true, 4), (16, true, 41), (17, true, 2), (21, true, 2), (25, true, 4), (27, true, 4), (28, true, 4), (29, true, 37), (32, true, 4), (33, true, 2), (34, true, 2), (35, true, 42), (36, true, 1), (38, true, 4), (39, true, 3), (40, true, 3), (42, true, 2), (43, true, 2), (45, true, 4), (46, true, 1), (48, true, 4), (50, true, 8), (51, true, 1), (52, true, 3), (54, true, 1), (57, true, 1), (59, true, 2), (60, true, 2), (62, true, 5), (63, true, 28), (64, true, 4), (65, true, 2), (66, true, 1), (67, true, 1), (68, true, 1), (69, true, 1), (70, true, 1), (72, true, 1), (74, true, 1), (75, true, 1), (77, true, 1), (81, true, 40), (83, true, 39), (85, true, 8), (86, false, 43), (87, false, 23)])
    (bcert := [(1188, false, 1), (1189, false, 1), (1190, false, 1), (1192, false, 1), (1193, false, 1), (1196, false, 1), (1198, false, 1), (1204, false, 1), (1206, false, 1), (1208, false, 1), (1220, false, 1), (1221, false, 1), (1224, false, 1), (1225, false, 1), (1236, false, 1), (1240, false, 1), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1270, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse41_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
