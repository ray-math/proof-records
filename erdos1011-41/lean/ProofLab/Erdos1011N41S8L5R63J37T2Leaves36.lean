import ProofLab.Erdos1011N41S8L5R63J37T2Sparse36

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf72 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse36)
    (cert := [(0, true, 2), (1, true, 1), (2, true, 3), (3, true, 1), (4, true, 1), (9, true, 3), (15, true, 1), (16, true, 1), (17, true, 7), (19, true, 15), (20, true, 1), (21, true, 6), (22, true, 5), (27, true, 1), (28, true, 2), (29, true, 1), (34, true, 2), (35, true, 2), (36, true, 3), (39, true, 1), (40, true, 2), (46, true, 2), (47, true, 3), (48, true, 2), (50, true, 3), (51, true, 2), (53, true, 3), (54, true, 1), (55, true, 1), (56, true, 1), (57, true, 2), (58, true, 1), (60, true, 1), (61, true, 2), (65, true, 2), (66, true, 3), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 1), (73, true, 7), (74, true, 1), (75, true, 7), (76, false, 15), (77, true, 6), (78, false, 5)])
    (bcert := [(1188, false, 2), (1189, false, 2), (1190, false, 2), (1192, false, 2), (1193, false, 2), (1196, false, 2), (1197, false, 2), (1198, false, 2), (1204, false, 2), (1206, false, 1), (1220, false, 2), (1221, false, 2), (1222, false, 2), (1224, false, 2), (1225, false, 2), (1228, false, 2), (1229, false, 2), (1230, false, 2), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1261, false, 1), (1262, false, 1), (1268, false, 1), (1284, false, 1), (1285, false, 1), (1286, false, 1), (1288, false, 1), (1289, false, 1), (1292, false, 1), (1293, false, 1), (1294, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse36_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf73 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], none, some (0 : Int)⟩, ⟨[(244, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(262, (1 : Int))], none, some (0 : Int)⟩, ⟨[(293, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse36)
    (cert := [(0, true, 9), (1, true, 7), (2, true, 13), (4, true, 6), (5, true, 1), (6, true, 2), (7, true, 2), (8, true, 2), (10, true, 5), (11, true, 1), (12, true, 1), (13, true, 1), (14, true, 2), (16, true, 33), (17, true, 1), (18, true, 1), (19, true, 44), (20, true, 3), (23, true, 2), (24, true, 12), (25, true, 2), (26, true, 2), (27, true, 3), (28, true, 3), (29, true, 3), (30, true, 31), (31, true, 3), (32, true, 5), (33, true, 1), (34, true, 12), (35, true, 12), (36, true, 44), (37, true, 2), (38, true, 3), (39, true, 2), (40, true, 7), (41, true, 6), (42, true, 1), (43, true, 1), (44, true, 8), (45, true, 5), (46, true, 7), (47, true, 7), (48, true, 8), (49, true, 1), (50, true, 9), (51, true, 13), (52, true, 2), (53, true, 11), (55, true, 3), (56, true, 3), (57, true, 3), (58, true, 3), (59, true, 4), (61, true, 7), (62, true, 4), (63, true, 4), (64, true, 4), (65, true, 7), (66, true, 7), (67, true, 7), (68, true, 4), (69, true, 7), (70, true, 7), (72, true, 4), (73, true, 65), (74, true, 33), (76, false, 45), (78, true, 16), (79, false, 31)])
    (bcert := [(1188, false, 7), (1189, false, 7), (1190, false, 7), (1192, false, 7), (1193, false, 3), (1196, false, 7), (1197, false, 7), (1198, false, 7), (1204, false, 7), (1206, false, 7), (1220, false, 7), (1221, false, 3), (1222, false, 7), (1224, false, 7), (1225, false, 3), (1228, false, 7), (1229, false, 3), (1230, false, 7), (1252, false, 4), (1253, false, 4), (1254, false, 4), (1256, false, 4), (1260, false, 4), (1261, false, 4), (1262, false, 4), (1268, false, 4), (1270, false, 4), (1284, false, 4), (1286, false, 4), (1288, false, 4), (1292, false, 4), (1294, false, 4)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse36_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
