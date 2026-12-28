import ProofLab.Erdos1011N41S8L5R63J37T2Sparse33

namespace ProofLab.Erdos1011N41

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf66 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], some (1 : Int), none⟩, ⟨[(260, (1 : Int))], none, some (0 : Int)⟩, ⟨[(204, (1 : Int))], none, some (0 : Int)⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse33)
    (cert := [(0, true, 4), (1, true, 1), (2, true, 6), (5, true, 2), (8, true, 3), (9, true, 3), (13, true, 1), (19, true, 4), (20, true, 1), (21, true, 16), (22, true, 6), (25, true, 14), (29, true, 1), (31, true, 5), (35, true, 3), (36, true, 2), (42, true, 1), (43, true, 14), (44, true, 5), (45, true, 3), (47, true, 4), (48, true, 4), (51, true, 1), (56, true, 3), (58, true, 2), (62, true, 3), (63, true, 1), (65, true, 1), (66, true, 3), (67, true, 2), (68, true, 1), (69, true, 2), (70, true, 2), (71, true, 2), (72, true, 1), (73, true, 2), (74, true, 2), (75, true, 2), (76, true, 1), (77, true, 2), (78, true, 1), (79, true, 1), (80, true, 20), (81, true, 16), (82, false, 6), (84, true, 8), (85, false, 17), (86, true, 5), (87, true, 4)])
    (bcert := [(1188, false, 3), (1189, false, 3), (1190, false, 3), (1192, false, 3), (1193, false, 2), (1196, false, 3), (1198, false, 3), (1204, false, 3), (1206, false, 2), (1208, false, 3), (1220, false, 3), (1221, false, 3), (1222, false, 2), (1224, false, 2), (1225, false, 2), (1228, false, 2), (1230, false, 2), (1236, false, 2), (1240, false, 2), (1252, false, 1), (1253, false, 1), (1254, false, 1), (1256, false, 1), (1257, false, 1), (1260, false, 1), (1262, false, 1), (1268, false, 1), (1272, false, 1), (1284, false, 1), (1285, false, 1), (1288, false, 1), (1289, false, 1), (1300, false, 1), (1304, false, 1), (1316, false, 1), (1317, false, 1), (1318, false, 1), (1324, false, 1), (1326, false, 1), (1348, false, 1), (1349, false, 1)]) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse33_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr

set_option maxRecDepth 65536 in
theorem erdos1011_lp_n41_s8l5_R63J37t2_leaf67 (x : Nat → Int)
    (hrows : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      r.Satisfies x)
    (hbounds : ∀ j, j < 2148 → 0 ≤ x j ∧ x j ≤ 1)
    (hidx : ∀ r ∈ erdos1011LPRows 8 5 5 39 13 0 63 37 2 ++ [⟨[(300, (1 : Int))], none, some (0 : Int)⟩, ⟨[(229, (1 : Int))], none, some (0 : Int)⟩, ⟨[(230, (1 : Int))], some (1 : Int), none⟩, ⟨[(244, (1 : Int))], none, some (0 : Int)⟩, ⟨[(308, (1 : Int))], none, some (0 : Int)⟩, ⟨[(237, (1 : Int))], none, some (0 : Int)⟩, ⟨[(260, (1 : Int))], some (1 : Int), none⟩],
      ∀ p ∈ r.coeffs, p.1 < 4096) :
    False := by
  apply erdos1011_lp_leaf_infeasible_subset (sparse := erdos1011LP_n41_s8l5_R63J37t2_sparse33)
    (cert := [(0, true, 14), (1, true, 7), (2, true, 14), (3, true, 13), (4, true, 14), (5, true, 14), (6, true, 14), (7, true, 1), (10, true, 7), (11, true, 1), (12, true, 7), (14, true, 7), (15, true, 1), (16, true, 1), (17, true, 2), (18, true, 13), (22, true, 48), (23, true, 1), (24, true, 7), (26, true, 14), (27, true, 14), (28, true, 7), (30, true, 93), (32, true, 1), (33, true, 1), (34, true, 15), (37, true, 1), (38, true, 21), (39, true, 1), (40, true, 2), (41, true, 13), (42, true, 7), (43, true, 7), (44, true, 7), (46, true, 14), (47, true, 7), (48, true, 7), (49, true, 7), (50, true, 14), (52, true, 1), (53, true, 15), (54, true, 15), (55, true, 29), (57, true, 8), (59, true, 8), (60, true, 1), (61, true, 6), (62, true, 13), (63, true, 14), (64, true, 14), (82, false, 55), (85, true, 28), (86, false, 93)])
    (bcert := []) ?_ (by decide +kernel) x hrows hbounds hidx
  intro r hr
  rw [erdos1011LP_n41_s8l5_R63J37t2_sparse33_eq] at hr
  exact erdos1011_lp_selectRows_mem _ _ hr


end ProofLab.Erdos1011N41
